// Büthe (6.2). See README.md for the fixed point errors and endpoint reduction.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using wide = __int128;
constexpr u64 limit = 50'000'000'000, width = 1 << 19;
constexpr u64 unit = 1ULL << 46, precision = 1ULL << 58, base = 1 << 16;
std::array<u64, base + 1> logs;

// 2 atanh(i / (2*base + i)), rounded down at each operation.
u64 log_entry(u64 i) {
    u64 z = wide(i) * precision / (2*base + i);
    u64 sum = 0, power = z;
    for (int j = 1; j <= 39; j += 2) {
        sum += power / j;
        power = wide(power) * z / precision;
        power = wide(power) * z / precision;
    }
    return 2*sum;
}

// The true log, in units of 2^-46, lies in [v,v+8].
u64 log_lower(u64 p) {
    int k = std::bit_width(p) - 1;
    u64 n = p * base, m = n >> k, a = m << k;
    u64 r = wide(n-a) * unit / a;
    return ((k*logs[base] + logs[m-base]) >> 12) + r - ((wide(r)*r >> 47) + 1);
}

std::vector<u64> primes;
std::vector<std::pair<u64,u64>> powers;
void prepare() {
    for (u64 i = 0; i <= base; ++i) logs[i] = log_entry(i);
    powers.emplace_back(2, 2);
    std::vector<bool> composite(1 + 224000);
    for (u64 p = 2; p*p <= limit; ++p) {
        if (composite[p]) continue;
        for (u64 i = p*p; i < composite.size(); i += p) composite[i] = true;
        if (p != 2) primes.push_back(p);
        for (u64 q = p*p; q <= limit; q *= p) powers.emplace_back(q, p);
    }
    std::sort(powers.begin(), powers.end());
}

// Enumerate prime powers in [lo,hi) in increasing order. lo is even.
template<class Visit>
void jumps(u64 lo, u64 hi, Visit visit) {
    std::vector<unsigned char> composite(width/2);
    if (lo == 0) composite[0] = 1;
    for (u64 p : primes) {
        if (p*p >= hi) break;
        u64 first = std::max(p*p, ((lo+p-1)/p)*p);
        if (first%2 == 0) first += p;
        for (u64 i = (first-lo)/2; i < width/2; i += p) composite[i] = 1;
    }
    auto it = std::lower_bound(powers.begin(), powers.end(), std::pair<u64,u64>{lo,0});
    auto flush = [&](u64 stop) {
        while (it != powers.end() && it->first < stop) {
            visit(it->first, log_lower(it->second));
            ++it;
        }
    };
    for (u64 n = lo+1; n < hi; n += 2) {
        if (composite[(n-lo)/2]) continue;
        flush(n);
        visit(n, log_lower(n));
    }
    flush(hi);
}

// For positive d check 100*d/unit <= c*sqrt(n), rounding up before squaring.
bool fits(wide d, u64 c, u64 n) {
    if (d <= 0) return true;
    if (d > wide(1'000'000)*unit) return false;
    wide t = (100*d + (1ULL<<30)-1) >> 30;
    return t*t <= (wide(c)*c*n << 32);
}

struct Sum {
    wide lower = 0;
    u64 count = 0;
    wide upper() const { return lower + 8*count; }
    void add(u64 v) { lower += v; ++count; }
    void check(u64 n) const {
        wide x = wide(n)*unit;
        if (!fits(upper()-x, 80, n) || !fits(x-lower, 81, n)) {
            std::fprintf(stderr, "inconclusive at %llu\n", (unsigned long long)n);
            std::exit(1);
        }
    }
};

struct Block {
    Sum sum;
    wide above = 0, below = 0;
    void sample(u64 n) {
        wide x = wide(n)*unit;
        above = std::max(above, sum.upper()-x);
        below = std::max(below, x-sum.lower);
    }
};

int main() {
    prepare();
    std::vector<Block> blocks(limit/width + 1);
    #pragma omp parallel for schedule(dynamic)
    for (u64 i = 0; i < blocks.size(); ++i) {
        u64 lo = i*width, hi = std::min(lo+width,limit+1);
        auto &b = blocks[i];
        b.above = -wide(lo)*unit;
        jumps(lo,hi,[&](u64 n, u64 v) {
            if (n >= 100) b.sample(n);
            b.sum.add(v);
            if (n >= 100) b.sample(n);
        });
        b.sample(hi-1);
    }
    Sum prefix;
    int replays = 0;
    for (u64 i = 0; i < blocks.size(); ++i) {
        u64 lo = i*width, hi = std::min(lo+width,limit+1);
        const auto &b = blocks[i];
        if (lo == 0 || !fits(b.above+prefix.upper(), 80, lo) ||
                       !fits(b.below-prefix.lower, 81, lo)) {
            ++replays;
            Sum s = prefix;
            jumps(lo,hi,[&](u64 n, u64 v) {
                if (n >= 100) s.check(n);
                s.add(v);
                if (n >= 100) s.check(n);
            });
            s.check(hi-1);
        }
        prefix.lower += b.sum.lower;
        prefix.count += b.sum.count;
    }
    // 100 is not a prime power. Check its value using exactly the jumps up to 100.
    Sum start;
    jumps(0,101,[&](u64, u64 v) { start.add(v); });
    start.check(100);
    std::printf("%zu blocks, %d replays, %llu prime powers through %llu\n",
        blocks.size(), replays, (unsigned long long)prefix.count, (unsigned long long)limit);
    std::puts("Both bounds passed.");
}
