# Checking Büthe (6.2)

Run `g++ -O3 -std=c++20 -fopenmp check.cpp -o /tmp/b62` and
`OMP_NUM_THREADS=12 /tmp/b62`. The check uses integer arithmetic, including
GCC's signed 128-bit type. OpenMP distributes blocks, not rounding decisions.
This is numerical evidence for `ButheNumerics.v1.eq_6_2`, not a Lean proof.

## Which points suffice?

At a prime power `p^j`, ψ jumps by `log p`. For constant ψ = a ≥ 0,
`(t-a)/√t` has derivative `(t+a)/(2t^(3/2)) > 0`. Check both limits at
each jump and the two closed endpoints. In particular checking only integer
values would miss the left limits. The initial sum starts at zero, not at 100.

Each block contains `2^19` consecutive integers, except possibly the last.
The odd sieve starts at the first odd multiple at least `max(lo,p²)` for each
odd prime `p ≤ √(hi-1)` and excludes 1. A separate sorted list contains 2
and every higher prime power, generated from primes up to `√limit < 224000`.
The two streams are disjoint. A final multiplication in the power loop is
at most `limit * 224000 < 2^64`.

`sample` records maxima of local ψ minus t and t minus local ψ, using the
upper and lower log sums respectively. Adding the upper prefix to the first
and subtracting the lower prefix from the second accounts for all earlier
blocks. The block test uses `√lo` in both bounds. If that loses too much,
`check` replays every jump with its own denominator. The first block always
replays, and 100 is checked separately. The last block includes the
upper endpoint. `fits` rounds a positive numerator times 100 up to a multiple
of `2^-16` before squaring. It rejects numerators above a million before
squaring, so both products fit in 128 bits.

## Log enclosure

Write `B = 2^16`. In units of `2^-58`, `log_entry(i)` bounds
`log(1+i/B)` from below using the odd Taylor series for twice the inverse
hyperbolic tangent at `z = i/(2B+i) ≤ 1/3`. The argument loses less than
one unit. If the previous power lost at most three units, multiplying by the
rounded argument and truncating loses at most `3/3 + 1 + 1 = 3` units in
all. Each of the 20 divisions therefore contributes at most four units of
error. Doubling gives 160 units. The remaining tail is bounded by
`2*(1/3)^41/(41*(1-1/9)) < 2^-58`.

Write `k = floor(log₂ p)`, `m = floor(p B / 2^k)` and
`u = p B / (m 2^k) - 1`. Then

    log p = k log 2 + log(m/B) + log(1+u),   0 ≤ u < 1/B.

The first two terms use the table. Since `k ≤ 35`, their combined error
in units of `2^-46` is below `36*161/4096 + 1 < 3` including the shift.
Their intermediate sum fits in 64 bits since `36 log 2 < 64`.
For the last term, round u down to r in these coarser units and use
`r-r²/2`, rounding the subtracted term strictly upwards. This is a lower
bound by monotonicity on `[0,1/B]`. Its loss is at most one unit from the
argument, one from the square and `2^46/(3 B³) < 1` from the Taylor tail.
Thus adding eight units per jump suffices. All logarithm products fit in
128 bits (the largest factor is at most `2^58`), and even `limit` summands
of size `36 * 2^46` fit in the signed accumulators.

The full run counted 2,119,675,217 prime powers, with 95,368 blocks and one
replay. Both bounds passed.
