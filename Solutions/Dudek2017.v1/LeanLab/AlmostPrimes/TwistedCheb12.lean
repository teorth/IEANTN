module

public import LeanLab.AlmostPrimes.DudekOdd2017
public import LeanLab.AlmostPrimes.AP12Theta

/-!
# A twisted Chebyshev lower bound for primes in the classes mod 12, run 20261205T1625Z-lean, W1

AI wrote the Lean code. KNOWN mathematics, a Chebyshev argument twisted by the three real
characters mod 12. Binary Goldbach is open.

The target is `ap12LowerFrom_013_1e9 : DudekOdd2017.AP12LowerFrom 0.13 (10 ^ 9)`, with no cited
input. The argument, scaled by four so that every weight is an integer:

* `LS M = ∑ n ≤ M, log n = ∑ d ≤ M, Λ d * ⌊M/d⌋` and, for a completely multiplicative `χ`,
  `tlog χ M = ∑ n ≤ M, χ n log n = ∑ d ≤ M, χ d Λ d F_χ ⌊M/d⌋` with `F_χ` the partial sum.
* `S4 r N` combines `LS ⌊N/k⌋` with weights `1, -1, -1, -2, 1, -2, 2, 2, -2, 6` at
  `k = 1, 2, 3, 5, 6, 10, 15, 20, 30, 60`, with `∑ b_k / k = 0`, and `tlog` of `χ4` at scales `1, 3`,
  of `χ3` at scales `1, 2, 20` with weights `1, 1, 2`, of `χ12` at scales `1, 5` with weights `1, 2`,
  each twisted by the value of the character at the target class `r`.
* `S4_eq`: `S4 r N = ∑ d ≤ N, Λ d * W4 r ⌊N/d⌋ d`, and `W4` depends only on `⌊N/d⌋ mod 720` and
  `d mod 12`. The kernel check `wcheck_true`, by `decide +kernel`, gives `W4 ≤ 4` on the target
  class and on the classes not prime to 12, and `W4 ≤ 0` on the other classes prime to 12.
* So `S4 r N ≤ 4 * theta12 + 4 * ψ - θ + 4 log 6`, and Stirling type bounds from Mathlib with
  the Abel bound `|tlog χ M| ≤ 2 log M` give `S4 r N ≥ 4 V N + 4 - 38 log N` with
  `V = log 2 / 20 + log 5 / 12 = 0.16877...`.
* Hence `theta12 a N > 0.13 N` for `N ≥ 10^9`, and `π ≥ θ / log` from `AP12Theta` closes it.
-/

@[expose] public section


open Finset Real
open ArithmeticFunction hiding log id

namespace LeanLab.AlmostPrimes.TwistedCheb12

open LeanLab.AlmostPrimes.AP12Theta LeanLab.AlmostPrimes.U1445DudekOdd

/-! ## The characters mod 12 and their partial sums -/

/-- The nonprincipal character mod 4. -/
def chi4 (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- The nonprincipal character mod 3. -/
def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The primitive real character mod 12, the product of `chi4` and `chi3`. -/
def chi12 (n : ℕ) : ℤ := chi4 n * chi3 n

/-- The partial sum of `chi4` up to `j`, in closed form. -/
def fs4 (j : ℕ) : ℤ := if j % 4 = 1 ∨ j % 4 = 2 then 1 else 0

/-- The partial sum of `chi3` up to `j`, in closed form. -/
def fs3 (j : ℕ) : ℤ := if j % 3 = 1 then 1 else 0

/-- The partial sum of `chi12` up to `j`, in closed form. -/
def fs12 (j : ℕ) : ℤ :=
  if 1 ≤ j % 12 ∧ j % 12 ≤ 4 then 1 else if 7 ≤ j % 12 ∧ j % 12 ≤ 10 then -1 else 0

/-- The partial sum of an integer valued function over `1 ≤ m ≤ M`. -/
def psum (χ : ℕ → ℤ) (M : ℕ) : ℤ := ∑ m ∈ Ioc 0 M, χ m

/-- `chi4` is completely multiplicative. PROVED, cases on residues mod 4. -/
lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt m (show 0 < 4 by norm_num)
  have hb := Nat.mod_lt n (show 0 < 4 by norm_num)
  generalize m % 4 = a at *
  generalize n % 4 = b at *
  interval_cases a <;> interval_cases b <;> simp

/-- `chi3` is completely multiplicative. PROVED, cases on residues mod 3. -/
lemma chi3_mul (m n : ℕ) : chi3 (m * n) = chi3 m * chi3 n := by
  unfold chi3
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt m (show 0 < 3 by norm_num)
  have hb := Nat.mod_lt n (show 0 < 3 by norm_num)
  generalize m % 3 = a at *
  generalize n % 3 = b at *
  interval_cases a <;> interval_cases b <;> simp

/-- `chi12` is completely multiplicative. PROVED. -/
lemma chi12_mul (m n : ℕ) : chi12 (m * n) = chi12 m * chi12 n := by
  simp only [chi12, chi4_mul, chi3_mul]; ring

/-- The partial sums of `chi4` in closed form. PROVED by induction on `M`. -/
lemma psum_chi4 (M : ℕ) : psum chi4 M = fs4 M := by
  induction M with
  | zero => simp [psum, fs4]
  | succ M ih =>
    rw [psum, Finset.sum_Ioc_succ_top (Nat.zero_le M), ← psum, ih]
    unfold fs4 chi4
    
    split_ifs <;> omega

/-- The partial sums of `chi3` in closed form. PROVED by induction on `M`. -/
lemma psum_chi3 (M : ℕ) : psum chi3 M = fs3 M := by
  induction M with
  | zero => simp [psum, fs3]
  | succ M ih =>
    rw [psum, Finset.sum_Ioc_succ_top (Nat.zero_le M), ← psum, ih]
    unfold fs3 chi3
    
    split_ifs <;> omega

/-- The partial sums of `chi12` in closed form. PROVED by induction on `M`. -/
lemma psum_chi12 (M : ℕ) : psum chi12 M = fs12 M := by
  induction M with
  | zero => simp [psum, fs12]
  | succ M ih =>
    rw [psum, Finset.sum_Ioc_succ_top (Nat.zero_le M), ← psum, ih]
    unfold fs12 chi12
    unfold chi4 chi3
    split_ifs <;> omega

/-! ## The two convolution identities -/

/-- `log ⌊M⌋! = ∑ d ≤ M, Λ d ⌊M/d⌋`, the sum of `log n` over `1 ≤ n ≤ M`. -/
noncomputable def LS (M : ℕ) : ℝ := ∑ n ∈ Ioc 0 M, log n

/-- The twisted sum `∑ n ≤ M, χ n log n`. -/
noncomputable def tlog (χ : ℕ → ℤ) (M : ℕ) : ℝ := ∑ n ∈ Ioc 0 M, (χ n : ℝ) * log n

/-- Legendre: `LS M = ∑ d ≤ M, Λ d ⌊M/d⌋`. PROVED from Mathlib `vonMangoldt_mul_zeta` and
`sum_Ioc_mul_zeta_eq_sum`. -/
lemma LS_eq (M : ℕ) : LS M = ∑ d ∈ Ioc 0 M, Λ d * ((M / d : ℕ) : ℝ) := by
  rw [LS, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  simp [log_apply]

/-- The twisted Legendre identity for a completely multiplicative `χ` with `χ 0 = 0`:
`∑ n ≤ M, χ n log n = ∑ d ≤ M, χ d Λ d F_χ ⌊M/d⌋`. PROVED from `log n = ∑ d ∣ n, Λ d`
and `sum_Ioc_mul_eq_sum_sum`. -/
lemma tlog_eq (χ : ℕ → ℤ) (h0 : χ 0 = 0) (hmul : ∀ m n, χ (m * n) = χ m * χ n) (M : ℕ) :
    tlog χ M = ∑ d ∈ Ioc 0 M, (χ d : ℝ) * Λ d * (psum χ (M / d) : ℝ) := by
  let F1 : ArithmeticFunction ℝ := ⟨fun n => (χ n : ℝ) * Λ n, by simp [h0]⟩
  let F2 : ArithmeticFunction ℝ := ⟨fun n => (χ n : ℝ), by simp [h0]⟩
  have key : ∀ n, (F1 * F2) n = (χ n : ℝ) * log n := by
    intro n
    rw [mul_apply]
    have hx : ∀ x ∈ n.divisorsAntidiagonal, F1 x.1 * F2 x.2 = (χ n : ℝ) * Λ x.1 := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      show (χ x.1 : ℝ) * Λ x.1 * (χ x.2 : ℝ) = (χ n : ℝ) * Λ x.1
      rw [← hx.1, hmul]
      push_cast
      ring
    rw [sum_congr rfl hx, ← mul_sum, Nat.sum_divisorsAntidiagonal (fun a _ => Λ a), vonMangoldt_sum]
  have h := sum_Ioc_mul_eq_sum_sum F1 F2 M
  simp only [key] at h
  rw [tlog, h]
  apply sum_congr rfl
  intro d _
  simp [F1, F2, psum]

/-- Extending a divisor sum at scale `k` to all `d ≤ N`, using `⌊⌊N/k⌋/d⌋ = ⌊⌊N/d⌋/k⌋` and
that the summand vanishes once `d > N / k`. PROVED. -/
lemma sum_scale (g h : ℕ → ℝ) (h0 : h 0 = 0) (N k : ℕ) (hk : 0 < k) :
    ∑ d ∈ Ioc 0 (N / k), g d * h (N / k / d) = ∑ d ∈ Ioc 0 N, g d * h (N / d / k) := by
  have hc : ∀ d, N / k / d = N / d / k := fun d => by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp only [hc]
  apply sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N k))
  intro d hd hnot
  simp only [mem_Ioc, not_and, not_le] at hd hnot
  have h1 : N / k < d := hnot hd.1
  have h2 : N < d * k := (Nat.div_lt_iff_lt_mul hk).mp h1
  have h3 : N / d / k = 0 := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt h2
  rw [h3, h0, mul_zero]

/-- The Abel bound: if every partial sum of `χ` has absolute value at most one, then
`|∑ n ≤ M, χ n log n| ≤ 2 log M`. Write `tlog χ M = F M log M + G M`; then
`G (M+1) - G M = -F M * (log (M+1) - log M)`, so `|G M| ≤ log M` by induction.
PROVED. -/
lemma abs_tlog_le (χ : ℕ → ℤ) (hF : ∀ m, |psum χ m| ≤ 1) (M : ℕ) :
    |tlog χ M| ≤ 2 * log M := by
  have hmono : ∀ M : ℕ, log (M : ℝ) ≤ log ((M + 1 : ℕ) : ℝ) := by
    intro M
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    exact log_le_log (by exact_mod_cast hM) (by push_cast; linarith)
  have hF' : ∀ m, |(psum χ m : ℝ)| ≤ 1 := fun m => by
    have := hF m
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hG : ∀ M : ℕ, |tlog χ M - psum χ M * log M| ≤ log M := by
    intro M
    induction M with
    | zero => simp [tlog, psum]
    | succ M ih =>
      have ht : tlog χ (M + 1) = tlog χ M + χ (M + 1) * log ((M + 1 : ℕ) : ℝ) := by
        rw [tlog, sum_Ioc_succ_top (Nat.zero_le M), ← tlog]
      have hp : (psum χ (M + 1) : ℝ) = psum χ M + χ (M + 1) := by
        rw [psum, sum_Ioc_succ_top (Nat.zero_le M), ← psum]
        push_cast
        ring
      have he : tlog χ (M + 1) - psum χ (M + 1) * log ((M + 1 : ℕ) : ℝ) =
          (tlog χ M - psum χ M * log M) -
            psum χ M * (log ((M + 1 : ℕ) : ℝ) - log M) := by
        rw [ht, hp]
        ring
      rw [he]
      have hd := hmono M
      have hδ : 0 ≤ log ((M + 1 : ℕ) : ℝ) - log M := by linarith
      have h1 := abs_sub (tlog χ M - psum χ M * log M)
        (psum χ M * (log ((M + 1 : ℕ) : ℝ) - log M))
      rw [abs_mul, abs_of_nonneg hδ] at h1
      have h2 : |(psum χ M : ℝ)| * (log ((M + 1 : ℕ) : ℝ) - log M) ≤
          log ((M + 1 : ℕ) : ℝ) - log M :=
        mul_le_of_le_one_left hδ (hF' M)
      linarith
  have hL : 0 ≤ log (M : ℝ) := Real.log_natCast_nonneg M
  have h3 := abs_add_le (tlog χ M - psum χ M * log M) (psum χ M * log M)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg hL] at h3
  have h4 : |(psum χ M : ℝ)| * log M ≤ log M := mul_le_of_le_one_left hL (hF' M)
  linarith [hG M]

/-! ## The combined weight and the kernel check -/

/-- The combined weight, times four, of `Λ d` in `S4 r N` at `n = ⌊N/d⌋`. -/
def W4 (r n d : ℕ) : ℤ :=
  ((n / 1 : ℕ) : ℤ) - (n / 2 : ℕ) - (n / 3 : ℕ) - 2 * (n / 5 : ℕ) + (n / 6 : ℕ) - 2 * (n / 10 : ℕ)
    + 2 * (n / 15 : ℕ) + 2 * (n / 20 : ℕ) - 2 * (n / 30 : ℕ) + 6 * (n / 60 : ℕ)
    + chi4 r * chi4 d * (fs4 (n / 1) + fs4 (n / 3))
    + chi3 r * chi3 d * (fs3 (n / 1) + fs3 (n / 2) + 2 * fs3 (n / 20))
    + chi12 r * chi12 d * (fs12 (n / 1) + 2 * fs12 (n / 5))

/-- The bound on `W4 r n d` by the class `s = d mod 12`. -/
def wbound (r s : ℕ) : ℤ := if s = r ∨ s % 2 = 0 ∨ s % 3 = 0 then 4 else 0

/-- The finite check over `n < 720`, `s < 12` and the four targets. -/
def wcheck : Bool :=
  (List.range 720).all fun n => (List.range 12).all fun s =>
    [1, 5, 7, 11].all fun r => decide (W4 r n s ≤ wbound r s)

set_option maxRecDepth 100000 in
/-- The kernel check, by `decide +kernel`. PROVED. -/
theorem wcheck_true : wcheck = true := by decide +kernel

/-- `W4` is periodic: period 720 in `n`, period 12 in `d`. PROVED by `omega`. -/
theorem W4_periodic (r n d : ℕ) : W4 r n d = W4 r (n % 720) (d % 12) := by
  have h4 : ∀ d, chi4 d = chi4 (d % 12) := by
    intro d; unfold chi4; rw [show d % 12 % 4 = d % 4 by omega]
  have h3 : ∀ d, chi3 d = chi3 (d % 12) := by
    intro d; unfold chi3; rw [show d % 12 % 3 = d % 3 by omega]
  unfold W4 chi12 fs4 fs3 fs12
  rw [h4 d, h3 d]
  rw [show n / 1 % 4 = n % 720 / 1 % 4 by omega, show n / 3 % 4 = n % 720 / 3 % 4 by omega,
    show n / 1 % 3 = n % 720 / 1 % 3 by omega, show n / 2 % 3 = n % 720 / 2 % 3 by omega,
    show n / 20 % 3 = n % 720 / 20 % 3 by omega, show n / 1 % 12 = n % 720 / 1 % 12 by omega,
    show n / 5 % 12 = n % 720 / 5 % 12 by omega]
  congr 1
  omega

/-- The weight bound for every `n` and `d`, at the four targets. PROVED from
`W4_periodic` and `wcheck_true`. -/
theorem W4_le (r n d : ℕ) (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) :
    W4 r n d ≤ wbound r (d % 12) := by
  rw [W4_periodic]
  have h := wcheck_true
  unfold wcheck at h
  simp only [List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, forall_eq_or_imp, forall_eq] at h
  have hn := Nat.mod_lt n (show 0 < 720 by norm_num)
  have hd := Nat.mod_lt d (show 0 < 12 by norm_num)
  have h' := h (n % 720) hn (d % 12) hd
  rcases hr with rfl | rfl | rfl | rfl
  · exact h'.1
  · exact h'.2.1
  · exact h'.2.2.1
  · exact h'.2.2.2

/-! ## The combination `S4` -/

/-- Four times the twisted Chebyshev combination for the target class `r`. -/
noncomputable def S4 (r N : ℕ) : ℝ :=
  LS N - LS (N / 2) - LS (N / 3) - 2 * LS (N / 5) + LS (N / 6) - 2 * LS (N / 10)
    + 2 * LS (N / 15) + 2 * LS (N / 20) - 2 * LS (N / 30) + 6 * LS (N / 60)
    + (chi4 r : ℝ) * (tlog chi4 N + tlog chi4 (N / 3))
    + (chi3 r : ℝ) * (tlog chi3 N + tlog chi3 (N / 2) + 2 * tlog chi3 (N / 20))
    + (chi12 r : ℝ) * (tlog chi12 N + 2 * tlog chi12 (N / 5))

/-- `LS ⌊N/k⌋` as a sum over all `d ≤ N`. PROVED from `LS_eq` and `sum_scale`. -/
lemma LS_scale (N k : ℕ) (hk : 0 < k) :
    LS (N / k) = ∑ d ∈ Ioc 0 N, Λ d * ((N / d / k : ℕ) : ℝ) := by
  rw [LS_eq]
  exact sum_scale (fun d => Λ d) (fun m => ((m : ℕ) : ℝ)) (by simp) N k hk

/-- `tlog χ ⌊N/k⌋` as a sum over all `d ≤ N`. PROVED from `tlog_eq` and `sum_scale`. -/
lemma tlog_scale (χ : ℕ → ℤ) (h0 : χ 0 = 0) (hmul : ∀ m n, χ (m * n) = χ m * χ n)
    (N k : ℕ) (hk : 0 < k) :
    tlog χ (N / k) = ∑ d ∈ Ioc 0 N, (χ d : ℝ) * Λ d * (psum χ (N / d / k) : ℝ) := by
  rw [tlog_eq χ h0 hmul]
  exact sum_scale (fun d => (χ d : ℝ) * Λ d) (fun m => (psum χ m : ℝ)) (by simp [psum]) N k hk

/-- `S4` as one sum over `d ≤ N` of `Λ d` times the weight `W4`. PROVED from `LS_eq`,
`tlog_eq`, `sum_scale` and the closed forms `psum_chi4`, `psum_chi3`, `psum_chi12`. -/
theorem S4_eq (r N : ℕ) : S4 r N = ∑ d ∈ Ioc 0 N, Λ d * (W4 r (N / d) d : ℝ) := by
  have h4 : chi4 0 = 0 := by decide
  have h3 : chi3 0 = 0 := by decide
  have h12 : chi12 0 = 0 := by decide
  have eL : ∀ k, 0 < k → LS (N / k) = _ := fun k hk => LS_scale N k hk
  have eT4 : ∀ k, 0 < k → tlog chi4 (N / k) = _ := fun k hk => tlog_scale chi4 h4 chi4_mul N k hk
  have eT3 : ∀ k, 0 < k → tlog chi3 (N / k) = _ := fun k hk => tlog_scale chi3 h3 chi3_mul N k hk
  have eT12 : ∀ k, 0 < k → tlog chi12 (N / k) = _ :=
    fun k hk => tlog_scale chi12 h12 chi12_mul N k hk
  have eL1 := eL 1 one_pos
  have eT41 := eT4 1 one_pos
  have eT31 := eT3 1 one_pos
  have eT121 := eT12 1 one_pos
  simp only [Nat.div_one] at eL1 eT41 eT31 eT121
  unfold S4
  rw [eL1, eL 2 (by norm_num), eL 3 (by norm_num), eL 5 (by norm_num), eL 6 (by norm_num),
    eL 10 (by norm_num), eL 15 (by norm_num), eL 20 (by norm_num), eL 30 (by norm_num),
    eL 60 (by norm_num), eT41, eT4 3 (by norm_num), eT31, eT3 2 (by norm_num),
    eT3 20 (by norm_num), eT121, eT12 5 (by norm_num)]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [psum_chi4, psum_chi3, psum_chi12]
  unfold W4
  simp only [Nat.div_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat]
  ring

/-- `wbound` is at most 4. PROVED. -/
lemma wbound_le (r s : ℕ) : wbound r s ≤ 4 := by
  unfold wbound; split_ifs <;> norm_num

/-- A class prime to 12 is one of `1, 5, 7, 11` mod 12. PROVED. -/
lemma class_of_coprime (a : ℕ) (ha : Nat.Coprime a 12) :
    a % 12 = 1 ∨ a % 12 = 5 ∨ a % 12 = 7 ∨ a % 12 = 11 := by
  have h2 : ¬ 2 ∣ a := fun h => by
    have := Nat.dvd_gcd h (show 2 ∣ 12 by norm_num)
    rw [ha] at this; omega
  have h3 : ¬ 3 ∣ a := fun h => by
    have := Nat.dvd_gcd h (show 3 ∣ 12 by norm_num)
    rw [ha] at this; omega
  omega

/-- A prime other than `2, 3` is odd and prime to 3. PROVED. -/
lemma prime_mod_six (d : ℕ) (hd : d.Prime) (h2 : d ≠ 2) (h3 : d ≠ 3) :
    d % 2 = 1 ∧ d % 3 ≠ 0 := by
  constructor
  · by_contra hc
    rcases Nat.Prime.eq_one_or_self_of_dvd hd 2 (by omega) with h | h <;> omega
  · intro h0
    rcases Nat.Prime.eq_one_or_self_of_dvd hd 3 (by omega) with h | h <;> omega

lemma ite_nn {p : Prop} [Decidable p] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if p then x else 0 := by
  split_ifs <;> simp [hx]

/-- `theta12` at an integer as a sum over `Ioc 0 N`. PROVED. -/
lemma theta12_nat (a N : ℕ) :
    theta12 a N = ∑ d ∈ Ioc 0 N, if d.Prime ∧ d % 12 = a % 12 then log d else 0 := by
  unfold theta12
  rw [Nat.floor_natCast, Icc_eq_cons_Ioc (Nat.zero_le N), sum_cons]
  simp [Nat.not_prime_zero]

/-- `ψ - θ` at an integer as a sum over `Ioc 0 N`. PROVED. -/
lemma psi_sub_theta_nat (N : ℕ) :
    Chebyshev.psi N - Chebyshev.theta N = ∑ d ∈ Ioc 0 N, if ¬ d.Prime then Λ d else 0 := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]

/-- The pointwise bound behind `S4_upper`. PROVED from `W4_le`. -/
lemma pt_bound (a N d : ℕ) (ha : Nat.Coprime a 12) :
    Λ d * (W4 (a % 12) (N / d) d : ℝ) ≤
      4 * ((if d.Prime ∧ d % 12 = a % 12 then log d else 0) + (if ¬ d.Prime then Λ d else 0)
        + (if d = 2 then log 2 else 0) + (if d = 3 then log 3 else 0)) := by
  have hcl := class_of_coprime a ha
  have hw := W4_le (a % 12) (N / d) d hcl
  have hw4 : (W4 (a % 12) (N / d) d : ℝ) ≤ 4 := by
    exact_mod_cast hw.trans (wbound_le _ _)
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  have l2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have l3 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
  have hld : 0 ≤ log (d : ℝ) := Real.log_natCast_nonneg d
  have n1 : 0 ≤ (if d.Prime ∧ d % 12 = a % 12 then log d else 0) := ite_nn hld
  have n2 : 0 ≤ (if ¬ d.Prime then Λ d else 0) := ite_nn hΛ
  have n3 : 0 ≤ (if d = 2 then log 2 else 0 : ℝ) := ite_nn l2
  have n4 : 0 ≤ (if d = 3 then log 3 else 0 : ℝ) := ite_nn l3
  have hm4 := mul_le_mul_of_nonneg_left hw4 hΛ
  by_cases hp : d.Prime
  · have hl : Λ d = log d := vonMangoldt_apply_prime hp
    by_cases hc : d % 12 = a % 12
    · rw [if_pos ⟨hp, hc⟩] at n1 ⊢
      nlinarith
    by_cases h2 : d = 2
    · subst h2
      have e1 : (if Nat.Prime 2 ∧ 2 % 12 = a % 12 then log ((2 : ℕ) : ℝ) else 0) = 0 :=
        if_neg (fun h => hc h.2)
      have e2 : (if ¬ Nat.Prime 2 then Λ 2 else 0) = 0 := if_neg (not_not.mpr hp)
      have e4 : (if (2 : ℕ) = 3 then log 3 else 0 : ℝ) = 0 := if_neg (by norm_num)
      rw [e1, e2, if_pos rfl, e4]
      have h' : Λ 2 = log 2 := by rw [hl]; norm_num
      rw [h'] at hm4 ⊢
      linarith
    by_cases h3 : d = 3
    · subst h3
      have e1 : (if Nat.Prime 3 ∧ 3 % 12 = a % 12 then log ((3 : ℕ) : ℝ) else 0) = 0 :=
        if_neg (fun h => hc h.2)
      have e2 : (if ¬ Nat.Prime 3 then Λ 3 else 0) = 0 := if_neg (not_not.mpr hp)
      have e3 : (if (3 : ℕ) = 2 then log 2 else 0 : ℝ) = 0 := if_neg (by norm_num)
      rw [e1, e2, e3, if_pos rfl]
      have h' : Λ 3 = log 3 := by rw [hl]; norm_num
      rw [h'] at hm4 ⊢
      linarith
    have hm := prime_mod_six d hp h2 h3
    have hb : wbound (a % 12) (d % 12) = 0 := by
      unfold wbound
      rw [if_neg]
      omega
    have hw0 : (W4 (a % 12) (N / d) d : ℝ) ≤ 0 := by
      have := hw; rw [hb] at this; exact_mod_cast this
    nlinarith
  · rw [if_pos hp] at n2 ⊢
    nlinarith

/-- The upper bound: weight at most 4 on the target class, on non primes and on `2, 3`, and at
most 0 on the other primes. PROVED. -/
theorem S4_upper (a N : ℕ) (ha : Nat.Coprime a 12) :
    S4 (a % 12) N ≤
      4 * (theta12 a N + (Chebyshev.psi N - Chebyshev.theta N) + log 6) := by
  rw [S4_eq]
  have hsum : ∑ d ∈ Ioc 0 N, (if d = 2 then log 2 else 0 : ℝ) +
      ∑ d ∈ Ioc 0 N, (if d = 3 then log 3 else 0 : ℝ) ≤ log 6 := by
    rw [sum_ite_eq', sum_ite_eq', show (6 : ℝ) = 2 * 3 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    have l2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
    have l3 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
    split_ifs <;> linarith
  calc ∑ d ∈ Ioc 0 N, Λ d * (W4 (a % 12) (N / d) d : ℝ)
      ≤ ∑ d ∈ Ioc 0 N, 4 * ((if d.Prime ∧ d % 12 = a % 12 then log d else 0)
          + (if ¬ d.Prime then Λ d else 0)
          + (if d = 2 then log 2 else 0) + (if d = 3 then log 3 else 0)) :=
        sum_le_sum fun d _ => pt_bound a N d ha
    _ = 4 * (theta12 a N + (Chebyshev.psi N - Chebyshev.theta N)
          + (∑ d ∈ Ioc 0 N, (if d = 2 then log 2 else 0 : ℝ)
            + ∑ d ∈ Ioc 0 N, (if d = 3 then log 3 else 0 : ℝ))) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, theta12_nat,
          psi_sub_theta_nat]
        ring
    _ ≤ _ := by linarith

/-- Mathlib's two sided bound on `∑ n ≤ x, log n` at `x = N / k`, written with `log N`. PROVED
from `Real.le_sum_log` and `Real.sum_log_le`. -/
lemma LS_bounds (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    (N : ℝ) / k * (log N - log k) - N / k - log N + 1 ≤ LS (N / k) ∧
      LS (N / k) ≤ (N : ℝ) / k * (log N - log k) - N / k + log N + 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hk hkN)
  have hx1 : 1 ≤ (N : ℝ) / k := by
    rw [one_le_div hk']; exact_mod_cast hkN
  have hlx : log ((N : ℝ) / k) = log N - log k := log_div hN'.ne' hk'.ne'
  have hlk : 0 ≤ log (k : ℝ) := Real.log_natCast_nonneg k
  have hfl : ⌊(N : ℝ) / k⌋₊ = N / k := Nat.floor_div_eq_div N k
  have hLS : LS (N / k) = ∑ n ∈ Ioc 0 ⌊(N : ℝ) / k⌋₊, log n := by rw [hfl]; rfl
  have lo := Real.le_sum_log hx1
  have hi := Real.sum_log_le hx1
  rw [← hLS, hlx] at lo hi
  constructor <;> linarith

/-- `-|y| ≤ c y` when `|c| ≤ 1`. PROVED. -/
lemma twist_ge (c : ℤ) (hc : |(c : ℝ)| ≤ 1) (y : ℝ) : -|y| ≤ (c : ℝ) * y := by
  have h1 := neg_abs_le ((c : ℝ) * y)
  have h2 : |(c : ℝ) * y| ≤ |y| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc
  linarith

lemma abs_chi4_le (n : ℕ) : |(chi4 n : ℝ)| ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

lemma abs_chi3_le (n : ℕ) : |(chi3 n : ℝ)| ≤ 1 := by
  unfold chi3; split_ifs <;> norm_num

lemma abs_chi12_le (n : ℕ) : |(chi12 n : ℝ)| ≤ 1 := by
  unfold chi12
  push_cast
  rw [abs_mul]
  exact mul_le_one₀ (abs_chi4_le n) (abs_nonneg _) (abs_chi3_le n)

/-- `|tlog χ ⌊N/k⌋| ≤ 2 log N` for the three characters. PROVED from `abs_tlog_le`. -/
lemma abs_tlog_scale_le (χ : ℕ → ℤ) (hF : ∀ m, |psum χ m| ≤ 1) (N k : ℕ) :
    |tlog χ (N / k)| ≤ 2 * log N := by
  have h := abs_tlog_le χ hF (N / k)
  have hm : log ((N / k : ℕ) : ℝ) ≤ log N := by
    rcases Nat.eq_zero_or_pos (N / k) with h0 | h0
    · rw [h0]; simp [Real.log_natCast_nonneg]
    · exact log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self N k)
  linarith

lemma psum_chi4_le (m : ℕ) : |psum chi4 m| ≤ 1 := by
  rw [psum_chi4]; unfold fs4; split_ifs <;> norm_num

lemma psum_chi3_le (m : ℕ) : |psum chi3 m| ≤ 1 := by
  rw [psum_chi3]; unfold fs3; split_ifs <;> norm_num

lemma psum_chi12_le (m : ℕ) : |psum chi12 m| ≤ 1 := by
  rw [psum_chi12]; unfold fs12; split_ifs <;> norm_num

/-- The lower bound from `Real.le_sum_log`, `Real.sum_log_le` and `abs_tlog_le`, for any `r`:
`S4 r N ≥ 4 V N + 4 - 38 log N` with `V = log 2 / 20 + log 5 / 12`. PROVED. -/
theorem S4_lower (r N : ℕ) (hN : 60 ≤ N) :
    4 * (log 2 / 20 + log 5 / 12) * N + 4 - 38 * log N ≤ S4 r N := by
  have b1 := LS_bounds N 1 one_pos (by omega)
  simp only [Nat.div_one, Nat.cast_one, log_one, div_one, sub_zero] at b1
  have b2 := LS_bounds N 2 (by norm_num) (by omega)
  have b3 := LS_bounds N 3 (by norm_num) (by omega)
  have b5 := LS_bounds N 5 (by norm_num) (by omega)
  have b6 := LS_bounds N 6 (by norm_num) (by omega)
  have b10 := LS_bounds N 10 (by norm_num) (by omega)
  have b15 := LS_bounds N 15 (by norm_num) (by omega)
  have b20 := LS_bounds N 20 (by norm_num) (by omega)
  have b30 := LS_bounds N 30 (by norm_num) (by omega)
  have b60 := LS_bounds N 60 (by norm_num) (by omega)
  simp only [Nat.cast_ofNat] at b2 b3 b5 b6 b10 b15 b20 b30 b60
  have l6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l10 : log (10 : ℝ) = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l15 : log (15 : ℝ) = log 3 + log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l20 : log (20 : ℝ) = 2 * log 2 + log 5 := by
    rw [show (20 : ℝ) = 2 * 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    ring
  have l30 : log (30 : ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  have l60 : log (60 : ℝ) = 2 * log 2 + log 3 + log 5 := by
    rw [show (60 : ℝ) = 2 * 2 * 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    ring
  rw [l6] at b6
  rw [l10] at b10
  rw [l15] at b15
  rw [l20] at b20
  rw [l30] at b30
  rw [l60] at b60
  have t41 := abs_tlog_scale_le chi4 psum_chi4_le N 1
  have t43 := abs_tlog_scale_le chi4 psum_chi4_le N 3
  have t31 := abs_tlog_scale_le chi3 psum_chi3_le N 1
  have t32 := abs_tlog_scale_le chi3 psum_chi3_le N 2
  have t320 := abs_tlog_scale_le chi3 psum_chi3_le N 20
  have t121 := abs_tlog_scale_le chi12 psum_chi12_le N 1
  have t125 := abs_tlog_scale_le chi12 psum_chi12_le N 5
  simp only [Nat.div_one] at t41 t31 t121
  have c4 := twist_ge (chi4 r) (abs_chi4_le r) (tlog chi4 N + tlog chi4 (N / 3))
  have c3 := twist_ge (chi3 r) (abs_chi3_le r)
    (tlog chi3 N + tlog chi3 (N / 2) + 2 * tlog chi3 (N / 20))
  have c12 := twist_ge (chi12 r) (abs_chi12_le r) (tlog chi12 N + 2 * tlog chi12 (N / 5))
  have a4 := abs_add_le (tlog chi4 N) (tlog chi4 (N / 3))
  have a3 := abs_add_le (tlog chi3 N + tlog chi3 (N / 2)) (2 * tlog chi3 (N / 20))
  have a3' := abs_add_le (tlog chi3 N) (tlog chi3 (N / 2))
  have a12 := abs_add_le (tlog chi12 N) (2 * tlog chi12 (N / 5))
  have m3 : |2 * tlog chi3 (N / 20)| = 2 * |tlog chi3 (N / 20)| := by
    rw [abs_mul, abs_two]
  have m12 : |2 * tlog chi12 (N / 5)| = 2 * |tlog chi12 (N / 5)| := by
    rw [abs_mul, abs_two]
  unfold S4
  linarith [b1.1, b2.2, b3.2, b5.2, b6.1, b10.2, b15.1, b20.1, b30.2, b60.1]

/-- `V = log 2 / 20 + log 5 / 12 > 0.1668`. PROVED, `log 5 ≥ 2 log 2 + 1 - 4/5`. -/
lemma V_gt : (0.1668 : ℝ) < log 2 / 20 + log 5 / 12 := by
  have h2 := Real.log_two_gt_d9
  have h54 : (1 : ℝ) / 5 ≤ log (5 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    norm_num at this ⊢
    linarith
  have h5 : log 5 = 2 * log 2 + log (5 / 4) := by
    rw [show (5 : ℝ) = 2 ^ 2 * (5 / 4) by norm_num, log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [h5]
  linarith

/-- The final numerics: from `S4_upper`, `S4_lower`, `V_gt` and Mathlib's
`Chebyshev.psi_sub_theta_le`, `theta12 a N > 0.13 N` for every `N ≥ 10^9`. PROVED. -/
theorem theta12_gt (a N : ℕ) (ha : Nat.Coprime a 12) (hN : 10 ^ 9 ≤ N) :
    0.13 * (N : ℝ) < theta12 a N := by
  have hNR : (10 ^ 9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have up := S4_upper a N ha
  have lo := S4_lower (a % 12) N (by omega)
  have hV := V_gt
  have hVN : 0.1668 * (N : ℝ) ≤ (log 2 / 20 + log 5 / 12) * N :=
    mul_le_mul_of_nonneg_right hV.le hN0.le
  have hps := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by linarith)
  set s := √(N : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s * s = N := Real.mul_self_sqrt hN0.le
  have hs : 31622 ≤ s := by
    rw [hsdef, Real.le_sqrt (by norm_num) hN0.le]
    linarith
  have hL : log (N : ℝ) = 2 * log s := by
    rw [hsdef, Real.log_sqrt hN0.le]; ring
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have h54 : log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h5 : log (5 : ℝ) = 2 * log 2 + log (5 / 4) := by
    rw [show (5 : ℝ) = 2 ^ 2 * (5 / 4) by norm_num, log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have h1000 : log (1000 : ℝ) = 3 * (log 2 + log 5) := by
    rw [show (1000 : ℝ) = (2 * 5) ^ 3 by norm_num, Real.log_pow,
      log_mul (by norm_num) (by norm_num)]
    norm_num
  have hl3 : log (3 : ℝ) ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hl6 : log (6 : ℝ) ≤ 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith
  have hls : log s ≤ s / 1000 + 6 := by
    have hpos : 0 < s / 1000 := by positivity
    have e := Real.log_le_sub_one_of_pos hpos
    rw [log_div (by positivity) (by norm_num)] at e
    linarith
  have p1 : s * log s ≤ s * (s / 1000 + 6) := mul_le_mul_of_nonneg_left hls hs0
  have p2 : 31622 * s ≤ s * s := mul_le_mul_of_nonneg_right hs hs0
  have hlog_s : 0 ≤ log s := Real.log_nonneg (by linarith)
  rw [hL] at lo hps
  nlinarith

/-- The real count at an integer is the `primesAP` count. PROVED. -/
lemma count12_eq (a x : ℕ) : count12 a x = ((primesAP x 12 a).card : ℝ) := by
  unfold count12 primesAP
  rw [Nat.floor_natCast]
  congr 2

/-- **The class bound mod 12 from `10^9` with constant `0.13`, unconditional.** PROVED from the
leaves above, all closed, no cited input. -/
theorem ap12LowerFrom_013_1e9 : DudekOdd2017.AP12LowerFrom 0.13 (10 ^ 9) := by
  intro a x ha hx
  have hxR : (10 ^ 9 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog : 0 < log (x : ℝ) := log_pos (by linarith)
  have ht := theta12_gt a x ha hx
  have hc := theta12_div_log_le_count12 a (by linarith : (2 : ℝ) ≤ x)
  rw [count12_eq] at hc
  exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hlog).mpr ht) hc

end LeanLab.AlmostPrimes.TwistedCheb12
