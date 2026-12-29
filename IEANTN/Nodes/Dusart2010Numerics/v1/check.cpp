// Copyright (c) 2026 IEANTN contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Teddy Tennant
// Prime endpoints for Dusart2010Numerics.v1. See README.md for bounds and usage.
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;
constexpr U Q = U{1} << 48;

// Endpoints in units of 1/Q. Only multiply intervals contained in [0, 1].
struct Interval {
    U lo, hi;
};

Interval mul(Interval a, Interval b) {
    return {U(W(a.lo) * b.lo / Q), U((W(a.hi) * b.hi + Q - 1) / Q)};
}

// log(a/b) = 2 atanh((a-b)/(a+b)), for b <= a <= 2b, b > 0.
Interval logRatio(U a, U b) {
    const W t = W(a - b) * Q;
    const Interval z{U(t / (a + b)), U((t + a + b - 1) / (a + b))};
    const Interval z2 = mul(z, z);
    Interval power = z;
    U lo = 0, hi = 0;
    for (U j = 1; j <= 31; j += 2) {
        lo += 2 * power.lo / j;
        hi += (2 * power.hi + j - 1) / j;
        power = mul(power, z2);
    }
    // Remainder <= 9/(4 * 3^33) < 1/Q.
    static_assert(9 * Q < 4 * 5559060566555523ULL);
    return {lo, hi + 1};
}

int main() {
    constexpr U start = 122568683, stop = 201182287;
    const Interval ln2 = logRatio(2, 1);
    W thetaLo = 0;
    U count = 0, k = 0;
    std::vector<bool> composite(stop + 1, false);
    for (U p = 2; p <= stop; ++p) {
        if (composite[p]) continue;
        for (U j = p * p; j <= stop; j += p) composite[j] = true;

        while ((U{1} << (k + 1)) <= p) ++k;
        const Interval r = logRatio(p, U{1} << k);
        if (p > start) {
            const W logHi = k * ln2.hi + r.hi;
            const W d = p > thetaLo / Q ? p - thetaLo / Q : 0;
            // Guard both factors before multiplying, even with NDEBUG.
            if (d > 100000 || logHi > 20 * Q || 20 * d * logHi * logHi > W(p) * Q * Q) {
                std::cerr << "Failure at " << p << '\n';
                return 1;
            }
            ++count;
        }
        // Check first: theta(p-1) does not include log p.
        thetaLo += k * ln2.lo + r.lo;
    }
    std::cout << "Passed: " << count << " prime endpoints\n";
}
