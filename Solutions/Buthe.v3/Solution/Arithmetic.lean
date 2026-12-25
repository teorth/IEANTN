/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Init
namespace Arithmetic

def half : Nat := 2^40
def base : Nat := 2^80
def repeatMask (j : Nat) := (base^j-1)/(base-1)*(half-1)
def proj (y m : Nat) := ((y / half) &&& m)

theorem hp : half > 0 := by decide
theorem bp : base > 1 := by decide
theorem bs : base = half * half := by decide

theorem bpos : base > 0 := Nat.lt_trans (by decide) bp

theorem base_step (j : Nat) : base ^ (j+1) - 1 = (base-1) + base * (base^j - 1) := by
  have hpj : base^j ≥ 1 := Nat.pow_pos bpos
  have hpb := bp
  have e : base ^ (j+1) - 1 = (base-1) + base * (base^j - 1) := by
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hc := Nat.mul_le_mul_left base hpj
    rw [Nat.mul_one] at hc
    omega
  exact e

theorem mask_step (j : Nat) : repeatMask (j+1) = (half-1) + base * repeatMask j := by
  have h : base-1 ∣ base^j-1 := by
    induction j with
    | zero => simp
    | succ n ih =>
      rw [base_step]
      apply Nat.dvd_add (Nat.dvd_refl _)
      obtain ⟨x, hx⟩ := ih
      exact ⟨base*x, by rw [hx]; ac_rfl⟩
  unfold repeatMask
  have key (x : Nat) : (x + (base-1))/(base-1) = x/(base-1) + 1 := by
    simpa only [Nat.mul_one] using Nat.add_mul_div_left x 1 (show 0 < base-1 by decide)
  rw [base_step, Nat.add_comm, key, Nat.mul_div_assoc _ h, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
    Nat.add_comm]

theorem proj_step (u v m : Nat) (hu : u < base) :
    proj (u+base*v) (half-1+base*m) = (u/half) + base * proj v m := by
  let x := u + base*v
  let y := half-1 + base*m
  have hb : half - 1 < base := by decide
  have b1 : y % base = half - 1 := by
    unfold y
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have b2 : y / base = m := by
    unfold y
    rw [Nat.add_mul_div_left _ _ bpos, Nat.div_eq_of_lt hb, Nat.zero_add]
  have x1 : x / half % half = u / half := by
    rw [← Nat.mod_mul_right_div_self, ← bs]
    unfold x
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have x2 : x / half / base = v / half := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    unfold x
    rw [Nat.add_mul_div_left _ _ bpos, Nat.div_eq_of_lt hu, Nat.zero_add]
  have p1 : proj x y % base = u / half := by
    unfold proj
    rw [show base = 2^80 from rfl, Nat.and_mod_two_pow, ← show base = 2^80 from rfl, b1]
    rw [show half = 2^40 from rfl, Nat.and_two_pow_sub_one_eq_mod, ← show half = 2^40 from rfl,
      bs, Nat.mod_mul_left_mod, x1]
  have p2 : proj x y / base = proj v m := by
    unfold proj
    rw [show base = 2^80 from rfl, Nat.and_div_two_pow, ← show base = 2^80 from rfl, x2, b2]
  exact (Nat.mod_add_div (proj x y) base).symm.trans (by rw [p1, p2])

theorem round_div {x d : Nat} (hd : 0 < d) (hx : d*x < half) :
    ((half + d - 1) / d * x) / half = x / d := by
  let r := (half+d-1)/d
  have bounds : half ≤ r*d ∧ r*d ≤ half + d := by
    have h1 := Nat.div_mul_le_self (half+d-1) d
    have h2 := Nat.lt_mul_div_succ (half+d-1) hd
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at h2
    unfold r
    omega
  have hi := Nat.lt_mul_div_succ x hd
  have lo := Nat.div_mul_le_self x d
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = (x/d*d) * half := by ac_rfl
      _ ≤ x * half := Nat.mul_le_mul_right _ lo
      _ ≤ x * (r*d) := Nat.mul_le_mul_left _ bounds.1
      _ = r*x*d := by ac_rfl
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    calc
      _ = (r*d)*x := by change r*x*d = _; ac_rfl
      _ ≤ (half+d)*x := Nat.mul_le_mul_right _ bounds.2
      _ = half*x+d*x := by rw [Nat.add_mul]
      _ < half*(x+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ half*(d*(x/d+1)) := Nat.mul_le_mul_left _ hi
      _ = _ := by ac_rfl

def pword (c : Nat → Nat) : Nat → Nat
 | 0 => 0
 | j+1 => c (j+1) * ((half+j+1-1) / (j+1)) + base * pword c j

def floors (c : Nat → Nat) (x : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => c (j+1) * (x/(j+1)) + floors c x j

theorem strip_base (x y : Nat) : (x+base*y) % (base-1) = (x+y) % (base-1) := by
  have e : x+base*y = (x+y) + (base-1)*y := by
    rw [Nat.add_assoc, Nat.add_comm y, ← Nat.succ_mul (base-1), Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.le_of_lt bp)]
  rw [e, Nat.add_mul_mod_self_left]

theorem pword_mod (c : Nat → Nat) (x j : Nat) (hc : ∀ i, c i ≤ 1) (hx : j*x < half) :
    proj (pword c j * x) (repeatMask j) % (base-1) = floors c x j % (base-1) := by
  induction j with
  | zero => simp [pword, floors, proj]
  | succ j ih =>
    have eq : c (j+1) = 0 ∨ c (j+1) = 1 := by have := hc (j+1); omega
    have hd : 0 < j+1 := by omega
    let u := c (j+1)*((half+(j+1)-1)/(j+1))*x
    have hu : u/half = c (j+1) * (x/(j+1)) := by
      unfold u
      rcases eq with e|e
      · simp [e]
      · simpa only [e, Nat.one_mul] using round_div hd hx
    have lt : u < base := by
      rw [bs, ← Nat.div_lt_iff_lt_mul hp, hu]
      have he := Nat.div_le_self x (j+1)
      have hm := Nat.mul_le_mul_right x hd
      rcases eq with e|e <;> simp only [e, Nat.zero_mul, Nat.one_mul] at hm ⊢ <;> omega
    have hx' : j*x < half := by rw [Nat.succ_mul] at hx; omega
    rw [pword, mask_step, Nat.add_mul, Nat.mul_assoc base, Nat.add_assoc half, proj_step _ _ _ lt,
        hu, strip_base, floors, Nat.add_mod, ih hx', ← Nat.add_mod]

theorem floors_le (c : Nat → Nat) (x j : Nat) (hc : ∀ i, c i ≤ 1) : floors c x j ≤ j*x := by
  induction j with
  | zero => simp [floors]
  | succ j ih =>
    rw [floors, Nat.succ_mul, Nat.add_comm]
    apply Nat.add_le_add ih
    exact Nat.le_trans (Nat.mul_le_mul (hc _) (Nat.div_le_self x _)) (by simp)

theorem pword_eq (c : Nat → Nat) (x j : Nat) (hc : ∀ i, c i ≤ 1) (hx : j*x < half) :
    proj (pword c j * x) (repeatMask j) % (base-1) = floors c x j := by
  rw [pword_mod c x j hc hx]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (floors_le c x j hc) hx) (by decide))


set_option maxHeartbeats 0
set_option maxRecDepth 16384

def mask (B : Nat) := ((1 <<< (80*B)) - 1) / (2^80-1) * (2^40-1)
def agg (P M x : Nat) := (((P*x) >>> 40) &&& M) % (2^80-1)
def dig (U k : Nat) := (U >>> (32*k)) % (2^32)
def bit (c k : Nat) := (c >>> (k-1)) % 2
def foldSum (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => f (i+j+1) + foldSum f i j


def mults (B U k : Nat) := foldSum (fun j => dig U (j*k)) 0 (B/k)
def test (B N R P H M U V k : Nat) : Bool :=
 (agg P M k == 1 + agg H M k) &&
 (agg P M (N/k) + (if k ≤ R then 1 else 0) + mults B V k == agg H M (N/k) + mults B U k)

def every (f : Nat → Bool) (i : Nat) : Nat → Bool
 | 0 => true
 | j+1 => f (i+j+1) && every f i j

def scale : Nat := 2^40
def horner (a b : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => scale / (17-2*j) + a * horner a b j / b

def ilog (n : Nat) :=
 let k := n.log2
 let a := n-2^k
 let b := n+2^k
 762123384785*k + 2*a*horner (a*a) (b*b) 9 / b

def val (N c e V k : Nat) :=
 let m := N/k
 bit c k * ((2*m+1)*ilog m) + 2*(dig V k * ilog k + scale*m*bit e k)

def weight (N c V k : Nat) : Nat := bit c k * (2*(N/k)+1) + 2*dig V k

structure Valid (N B R c e up un p h ap an : Nat) : Prop where
  bounds : 1 ≤ B ∧ B*B ≤ N ∧ N < (B+1)^2 ∧ N*B < 2^40 ∧ N < 2^26 ∧ R^3 ≤ N ∧ R ≤ B
  p_eq : pword (bit c) B = p
  h_eq : pword (bit e) B = h
  tests : ∀ k, 0 < k → k ≤ B → test B N R p h (mask B) up un k = true
  valp : foldSum (val N c e un) 0 B = ap
  valn : foldSum (val N e c up) 0 B = an
  err : foldSum (weight N c un) 0 B ≤ 10^9
  constant : foldSum (bit c) 0 B ≤ foldSum (bit e) 0 B + 8
  finish : ap + 2*scale*9 ≤ an + 2*scale*N ∧
    81*N*(2*scale)^2 ≤ 25*(an+2*scale*N-(ap+2*scale*9))^2

theorem of_every {f : Nat → Bool} {i j : Nat} (h : every f i j = true) :
    ∀ k, i < k → k ≤ i+j → f k = true := by
  induction j with
  | zero => intros; omega
  | succ j ih =>
    rw [every, Bool.and_eq_true] at h
    intro k hk hu
    by_cases e : k = i+j+1
    · exact e ▸ h.1
    · exact ih h.2 k hk (by omega)

theorem check_next {f : Nat → Bool} {i j : Nat} (h : every f i j = true)
    (g : ∀ k, 0 < k → k ≤ i → f k = true) : ∀ k, 0 < k → k ≤ i+j → f k = true := by
  intro k hk hu
  exact if hx : k ≤ i then g k hk hx else of_every h k (by omega) hu

theorem bit_le_one (c k : Nat) : bit c k ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem mask_eq (B : Nat) : mask B = repeatMask B := by
  unfold mask repeatMask half base
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

theorem agg_eq (c B x : Nat) (hx : B*x < half) :
    agg (pword (bit c) B) (mask B) x = floors (bit c) x B := by
  unfold agg
  rw [Nat.shiftRight_eq_div_pow, mask_eq]
  exact pword_eq _ _ _ (bit_le_one _) hx

theorem floors_zero (c : Nat → Nat) (j : Nat) : floors c 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [floors, ih]

variable {N B R c e up un p h ap an : Nat}

theorem Valid.allCoeffs (cert : Valid N B R c e up un p h ap an) (k : Nat) (hk : 0 < k)
    (hkn : k ≤ N) :
    floors (bit c) (N/k) B + (if k ≤ R then 1 else 0) + mults B un k =
      (if k ≤ B then 0 else 1) + floors (bit e) (N/k) B + mults B up k := by
  obtain ⟨hb, hsq, hs, hl, _, _, hr⟩ := cert.bounds
  have agg_bound (x : Nat) (hx : x ≤ N) : B*x < half := by
    rw [Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right B hx) hl
  by_cases hx : k ≤ B
  · have h1 := cert.tests k hk hx
    rw [test, Bool.and_eq_true, ← cert.p_eq, ← cert.h_eq] at h1
    have h2 := h1.2
    rw [beq_iff_eq, agg_eq _ _ _ (agg_bound _ (Nat.div_le_self N k)),
      agg_eq _ _ _ (agg_bound _ (Nat.div_le_self N k))] at h2
    simp only [hx, ↓reduceIte, Nat.zero_add]
    exact h2
  · have hlt : N/k < B+1 := by
      rw [Nat.div_lt_iff_lt_mul hk]
      rw [Nat.pow_two] at hs
      exact Nat.lt_of_lt_of_le hs (Nat.mul_le_mul_left _ (by omega))
    have h1 := cert.tests (N/k) (Nat.div_pos hkn hk) (by omega)
    rw [test, Bool.and_eq_true, ← cert.p_eq, ← cert.h_eq] at h1
    have h2 := h1.1
    rw [beq_iff_eq, agg_eq _ _ _ (agg_bound _ (Nat.div_le_self N k)),
      agg_eq _ _ _ (agg_bound _ (Nat.div_le_self N k))] at h2
    simp [mults, Nat.div_eq_of_lt (Nat.lt_of_not_ge hx), foldSum, hx,
      show ¬ k ≤ R by omega, h2]


end Arithmetic
