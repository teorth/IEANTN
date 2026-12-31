# Prime left limits for Dusart2010.v2

Run from this directory with a C++17 compiler supporting `unsigned __int128`
(tested with GCC 15.2.0):

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wconversion check.cpp -o /tmp/check-dusart
/tmp/check-dusart
```

Result (exit status 0):

```text
Passed: 4161459 prime endpoints
```

This is numerical evidence, not a Lean solution. There are no input files or
floating-point operations.

## What the loop checks

The sieve visits every integer from 2 through 201182287 inclusive. Each
composite has a least prime divisor `q` and is marked when visiting `q`,
since it is a multiple of `q` at least `q²`. No prime is marked. We sum from
2, but only test primes `p > 122568683`. **Test before adding `log p`**:
`thetaLo/Q` bounds from below the sum over primes strictly below `p`, which
is `Chebyshev.theta (p - 1)` in the statement.

Write `Q = 2^48`. With `H = logHi` an upper bound for `Q log p`, set
`d = max(0, p - floor(thetaLo/Q))`. Then `p - θ(p - 1) ≤ d`. The test
`20 d H² ≤ p Q²` implies `20 d (log p)² ≤ p`, as `d ≥ 0` and `0 < log p ≤ H/Q`.
Division gives the claimed weak inequality, with `0.05 = 1/20` exactly.

## Log intervals

The running `k` is increased until `2^k ≤ p < 2^(k+1)`. Use
`log p = k log 2 + log(p/2^k)`. In both calls to `logRatio(a,b)`,
`0 < b ≤ a ≤ 2b`. Put `z = (a-b)/(a+b)`, so `0 ≤ z ≤ 1/3`. Integrating
the geometric series for `2/(1-z²)` gives `log(a/b) = 2 ∑ z^j/j` over
positive odd `j`. After `j = 31`, the omitted positive terms sum to at most

```
2 (1/3)^33 / (1 - 1/9) = 9 / (4 * 5559060566555523) < 1/Q.
```

All interval endpoints are integers in units of `1/Q`. Integer division
rounds down; adding the divisor minus one first rounds up. This encloses `z`
and, by multiplying nonnegative lower endpoints together and upper endpoints
together and dividing out one `Q`, also encloses `z²` and each successive
odd power. The same rounding rule encloses each term. Adding one unit to
the upper sum covers the tail.

## Integer bounds

* `p < 2^28`, even on loop exit. The sieve's `p*p` and increments fit in
  64 bits. `k ≤ 27`, so shifts are at most 28. `a+b < 2^29`; the scaled
  ratio numerator including rounding is less than `2^78` in 128 bits.
* Scaled `z` and all rounded powers stay in `[0,Q]`, since even the ceiling
  of `Q²/Q` is `Q`. Products with rounding are below `2^97`. Term numerators
  are at most `2Q+30`, and each rounded term at most `2Q`. Each 16-term
  sum including the tail is at most `32Q+1`. Thus each combined log endpoint
  is at most `28(32Q+1) < 2^58`, within 64 bits. The entire accumulator is
  below `2^86` in 128 bits.
* Subtractions are guarded or nonnegative by construction. The comparison
  uses 128-bit operands and short-circuits on failure of either size guard.
  Its left side is at most `20 * 100000 * 20² * Q² < 2^128` and its right
  side is below `2^28 * Q²`.
