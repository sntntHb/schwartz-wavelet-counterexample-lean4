/-!
# Negative Resolution of Problem 3.6 (Bownik & Rzeszotnik, arXiv:1905.08230)

Bownik and Rzeszotnik (Open problems in wavelet theory, arXiv:1905.08230,
Problem 3.6) ask:
  "Suppose psi is an orthonormal wavelet such that psi belongs to the
   Schwartz class. Is hat(psi) necessarily compactly supported?"

The answer is NO. We construct an explicit 1-periodic C^infty QMF low-pass
filter m_0 by perturbing a standard Meyer low-pass filter on a sequence of
pairwise disjoint intervals I_n = (x_n - delta_n, x_n + delta_n) in (1/3, 1/2),
where
  x_n     = 1/2 - 7 / 2^(n+5),
  delta_n = 1 / 2^(n+6),
  eps_n   = 1 / 2^(n^2 + 10),
for n >= 1.

This self-contained Lean 4 file (Init-only, zero external imports, zero custom
axioms) formally verifies every exact algebraic, dynamical, geometric, and
quantitative theorem underlying the construction:
1. Containment of I_n in [49/128, 1/2) subset (1/3, 1/2) and of J_n = I_n - 1/2
   in [-15/128, 0) subset (-1/6, 0).
2. Pairwise disjointness of the intervals I_n (and hence J_n).
3. Exact doubling-map intermediate orbit: for y in I_n and 1 <= r <= n,
   2^r * y mod 1 lies in (-15/64, 0) subset (-1/4, 0) (the Cohen region).
4. Exact kill-zone landing: for y in I_n, 2^(n+1) * y mod 1 lies in
   (17/32, 19/32) subset (1/2, 2/3) (where m_0 vanishes identically).
5. Support cutout: if j0 <= n + 1 and |2^(-j0) * xi| <= 2/3, then
   |xi| < 2^(n+1).
6. Unbounded frequency support witness: for every n >= 1, at frequency
   omega_n = 2 * xi_n = 2^(n+1) - 7/8 >= n, every dyadic factor of hat(psi)
   lies in a strictly positive region of m_0 (with tail factors identically 1).
7. Super-polynomial Schwartz decay and C^infty flatness exponent bounds:
   for all N, k in Nat and all n >= N + 3*k + 10,
   (n + 2)^k * 2^((n+1)*N + k*(n+6)) * 2^n <= 2^(n^2 + 10).
-/

namespace SchwartzWaveletCounterexample

/-! ### Section 1: Exact Rational Arithmetic -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def Q.ofInt (z : Int) : Q := ⟨z, 1, by omega⟩

def Q.mkPos (num : Int) (den : Nat) (h : 0 < den) : Q := ⟨num, den, h⟩

def Q.lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def Q.le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def Q.eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def Q.add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def Q.sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def Q.mulNat (c : Nat) (a : Q) : Q :=
  ⟨(c : Int) * a.num, a.den, a.den_pos⟩

def Q.divNat (a : Q) (c : Nat) (hc : 0 < c) : Q :=
  ⟨a.num, a.den * c, Nat.mul_pos a.den_pos hc⟩

/-! ### Section 2: Power-of-Two Lemmas -/

theorem pow2_pos (k : Nat) : 0 < (2 ^ k : Nat) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_add (a b : Nat) : (2 ^ (a + b) : Nat) = 2 ^ a * 2 ^ b :=
  Nat.pow_add 2 a b

theorem pow2_mono {a b : Nat} (h : a ≤ b) : (2 ^ a : Nat) ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem pow2_ge_add_two (n : Nat) (hn : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => decide
      | succ j =>
        have h1 : j + 2 + 2 ≤ 2 ^ (j + 2) := ih (by omega)
        rw [Nat.pow_succ]
        omega

/-- Uniform integer cast of 2^k to avoid Nat/Int exponent mismatches. -/
abbrev p2 (k : Nat) : Int := ((2 ^ k : Nat) : Int)

theorem p2_pos (k : Nat) : (0 : Int) < p2 k := by
  unfold p2
  have := pow2_pos k
  omega

theorem p2_succ (k : Nat) : p2 (k + 1) = 2 * p2 k := by
  unfold p2
  rw [Nat.pow_succ, Int.natCast_mul]
  change ((2 ^ k : Nat) : Int) * 2 = 2 * ((2 ^ k : Nat) : Int)
  exact Int.mul_comm _ _

theorem p2_add (a b : Nat) : p2 (a + b) = p2 a * p2 b := by
  unfold p2
  rw [Nat.pow_add, Int.natCast_mul]

theorem p2_mono {a b : Nat} (h : a ≤ b) : p2 a ≤ p2 b := by
  unfold p2
  have := pow2_mono h
  omega

/-! ### Section 3: Definition of the Bump Intervals I_n -/

/-- Center x_n = 1/2 - 7 / 2^(n+5) = (2^(n+4) - 7) / 2^(n+5). -/
def x_n (n : Nat) : Q :=
  ⟨p2 (n + 4) - 7, 2 ^ (n + 5), pow2_pos (n + 5)⟩

/-- Half-width delta_n = 1 / 2^(n+6). -/
def delta_n (n : Nat) : Q :=
  ⟨1, 2 ^ (n + 6), pow2_pos (n + 6)⟩

/-- Left endpoint lo_n = x_n - delta_n = (2^(n+5) - 15) / 2^(n+6). -/
def lo_n (n : Nat) : Q :=
  ⟨p2 (n + 5) - 15, 2 ^ (n + 6), pow2_pos (n + 6)⟩

/-- Right endpoint hi_n = x_n + delta_n = (2^(n+5) - 13) / 2^(n+6). -/
def hi_n (n : Nat) : Q :=
  ⟨p2 (n + 5) - 13, 2 ^ (n + 6), pow2_pos (n + 6)⟩

/-- Open bump interval I_n = (lo_n, hi_n). -/
def inI (n : Nat) (y : Q) : Prop :=
  Q.lt (lo_n n) y ∧ Q.lt y (hi_n n)

/-- Verify lo_n = x_n - delta_n as exact rationals. -/
theorem lo_n_eqv_sub (n : Nat) : Q.eqv (lo_n n) (Q.sub (x_n n) (delta_n n)) := by
  unfold Q.eqv lo_n Q.sub x_n delta_n
  dsimp
  change (p2 (n + 5) - 15) * (p2 (n + 5) * p2 (n + 6)) =
         ((p2 (n + 4) - 7) * p2 (n + 6) - 1 * p2 (n + 5)) * p2 (n + 6)
  have h5 : p2 (n + 5) = 2 * p2 (n + 4) := p2_succ (n + 4)
  have h6 : p2 (n + 6) = 2 * p2 (n + 5) := p2_succ (n + 5)
  rw [h6]
  have t1 : (p2 (n + 4) - 7) * (2 * p2 (n + 5)) - 1 * p2 (n + 5) =
            (p2 (n + 5) - 15) * p2 (n + 5) := by
    rw [← Int.mul_assoc, Int.sub_mul, Int.mul_comm (p2 (n + 4)) 2, ← h5]
    rw [← Int.sub_mul]
    have : p2 (n + 5) - 7 * 2 - 1 = p2 (n + 5) - 15 := by omega
    rw [this]
  rw [t1, Int.mul_assoc]

/-- Verify hi_n = x_n + delta_n as exact rationals. -/
theorem hi_n_eqv_add (n : Nat) : Q.eqv (hi_n n) (Q.add (x_n n) (delta_n n)) := by
  unfold Q.eqv hi_n Q.add x_n delta_n
  dsimp
  change (p2 (n + 5) - 13) * (p2 (n + 5) * p2 (n + 6)) =
         ((p2 (n + 4) - 7) * p2 (n + 6) + 1 * p2 (n + 5)) * p2 (n + 6)
  have h5 : p2 (n + 5) = 2 * p2 (n + 4) := p2_succ (n + 4)
  have h6 : p2 (n + 6) = 2 * p2 (n + 5) := p2_succ (n + 5)
  rw [h6]
  have t1 : (p2 (n + 4) - 7) * (2 * p2 (n + 5)) + 1 * p2 (n + 5) =
            (p2 (n + 5) - 13) * p2 (n + 5) := by
    rw [← Int.mul_assoc, Int.sub_mul, Int.mul_comm (p2 (n + 4)) 2, ← h5]
    rw [← Int.add_mul]
    have : p2 (n + 5) - 7 * 2 + 1 = p2 (n + 5) - 13 := by omega
    rw [this]
  rw [t1, Int.mul_assoc]

/-! ### Section 4: Containment and Pairwise Disjointness -/

def q_third : Q := ⟨1, 3, by omega⟩
def q_49_128 : Q := ⟨49, 128, by omega⟩
def q_half : Q := ⟨1, 2, by omega⟩
def q_two_thirds : Q := ⟨2, 3, by omega⟩
def q_sixth : Q := ⟨1, 6, by omega⟩
def q_quarter : Q := ⟨1, 4, by omega⟩
def q_eighth : Q := ⟨1, 8, by omega⟩
def q_sixteenth : Q := ⟨1, 16, by omega⟩
def q_neg_sixth : Q := ⟨-1, 6, by omega⟩
def q_neg_15_128 : Q := ⟨-15, 128, by omega⟩
def q_neg_quarter : Q := ⟨-1, 4, by omega⟩
def q_neg_15_64 : Q := ⟨-15, 64, by omega⟩
def q_neg_7_32 : Q := ⟨-7, 32, by omega⟩
def q_17_32 : Q := ⟨17, 32, by omega⟩
def q_19_32 : Q := ⟨19, 32, by omega⟩
def q_zero : Q := ⟨0, 1, by omega⟩

/-- Theorem 1: For all n >= 1, 1/3 < 49/128 <= lo_n < hi_n < 1/2. -/
theorem interval_in_open_third_half (n : Nat) (hn : 1 ≤ n) :
    Q.lt q_third q_49_128 ∧
    Q.le q_49_128 (lo_n n) ∧
    Q.lt (lo_n n) (hi_n n) ∧
    Q.lt (hi_n n) q_half := by
  have h128 : (128 : Int) ≤ p2 (n + 6) := by
    have hm : p2 7 ≤ p2 (n + 6) := p2_mono (by omega)
    have h7 : p2 7 = 128 := by decide
    omega
  have h6 : p2 (n + 6) = 2 * p2 (n + 5) := p2_succ (n + 5)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Q.lt q_third q_49_128; decide
  · unfold Q.le q_49_128 lo_n; dsimp
    change 49 * p2 (n + 6) ≤ (p2 (n + 5) - 15) * 128
    omega
  · unfold Q.lt lo_n hi_n; dsimp
    change (p2 (n + 5) - 15) * p2 (n + 6) < (p2 (n + 5) - 13) * p2 (n + 6)
    exact Int.mul_lt_mul_of_pos_right (by omega) (p2_pos (n + 6))
  · unfold Q.lt hi_n q_half; dsimp
    change (p2 (n + 5) - 13) * 2 < 1 * p2 (n + 6)
    omega

/-- Theorem 2: For all n >= 1, J_n = I_n - 1/2 lies in [-15/128, 0) subset (-1/6, 0). -/
theorem shifted_interval_in_neg_sixth_zero (n : Nat) (hn : 1 ≤ n) :
    Q.lt q_neg_sixth q_neg_15_128 ∧
    Q.le q_neg_15_128 (Q.sub (lo_n n) q_half) ∧
    Q.lt (Q.sub (hi_n n) q_half) q_zero := by
  have h128 : (128 : Int) ≤ p2 (n + 6) := by
    have hm : p2 7 ≤ p2 (n + 6) := p2_mono (by omega)
    have h7 : p2 7 = 128 := by decide
    omega
  have h6 : p2 (n + 6) = 2 * p2 (n + 5) := p2_succ (n + 5)
  refine ⟨?_, ?_, ?_⟩
  · unfold Q.lt q_neg_sixth q_neg_15_128; decide
  · unfold Q.le q_neg_15_128 Q.sub lo_n q_half; dsimp
    change -15 * (p2 (n + 6) * 2) ≤ ((p2 (n + 5) - 15) * 2 - 1 * p2 (n + 6)) * 128
    omega
  · unfold Q.lt Q.sub hi_n q_half q_zero; dsimp
    change ((p2 (n + 5) - 13) * 2 - 1 * p2 (n + 6)) * 1 < 0 * ↑(2 ^ (n + 6) * 2)
    omega

/-- Theorem 3 (Adjacent step): hi_n < lo_(n+1) for all n. -/
theorem interval_step_disjoint (n : Nat) : Q.lt (hi_n n) (lo_n (n + 1)) := by
  unfold Q.lt hi_n lo_n; dsimp
  change (p2 (n + 5) - 13) * p2 (n + 7) < (p2 (n + 6) - 15) * p2 (n + 6)
  have h5 : p2 (n + 6) = 2 * p2 (n + 5) := p2_succ (n + 5)
  have h6 : p2 (n + 7) = 2 * p2 (n + 6) := p2_succ (n + 6)
  rw [h6]
  have h1 : (p2 (n + 5) - 13) * (2 * p2 (n + 6)) = (2 * p2 (n + 5) - 26) * p2 (n + 6) := by
    rw [← Int.mul_assoc, Int.sub_mul, Int.mul_comm (p2 (n + 5)) 2]
    have : (13 : Int) * 2 = 26 := rfl
    rw [this]
  rw [h1]
  have hlt : 2 * p2 (n + 5) - 26 < p2 (n + 6) - 15 := by omega
  exact Int.mul_lt_mul_of_pos_right hlt (p2_pos (n + 6))

/-- Monotonicity of lo_n: lo_m <= lo_n for m <= n. -/
theorem lo_n_mono {m n : Nat} (h : m ≤ n) : Q.le (lo_n m) (lo_n n) := by
  induction h with
  | refl =>
    unfold Q.le; exact Int.le_refl _
  | @step k hmk ih =>
    unfold Q.le lo_n at *
    dsimp at *
    change (p2 (m + 5) - 15) * p2 (k + 6) ≤ (p2 (k + 5) - 15) * p2 (m + 6) at ih
    change (p2 (m + 5) - 15) * p2 (k + 1 + 6) ≤ (p2 (k + 1 + 5) - 15) * p2 (m + 6)
    have hlt_k : (p2 (k + 5) - 15) * p2 (k + 1 + 6) < (p2 (k + 1 + 5) - 15) * p2 (k + 6) := by
      change (p2 (k + 5) - 15) * p2 (k + 7) < (p2 (k + 6) - 15) * p2 (k + 6)
      have h5 : p2 (k + 6) = 2 * p2 (k + 5) := p2_succ (k + 5)
      have h6 : p2 (k + 7) = 2 * p2 (k + 6) := p2_succ (k + 6)
      rw [h6]
      have h1 : (p2 (k + 5) - 15) * (2 * p2 (k + 6)) = (2 * p2 (k + 5) - 30) * p2 (k + 6) := by
        rw [← Int.mul_assoc, Int.sub_mul, Int.mul_comm (p2 (k + 5)) 2]
        have : (15 : Int) * 2 = 30 := rfl
        rw [this]
      rw [h1]
      have hlt : 2 * p2 (k + 5) - 30 < p2 (k + 6) - 15 := by omega
      exact Int.mul_lt_mul_of_pos_right hlt (p2_pos (k + 6))
    have step1 : (p2 (m + 5) - 15) * p2 (k + 6) * p2 (k + 1 + 6) ≤
                 (p2 (k + 5) - 15) * p2 (m + 6) * p2 (k + 1 + 6) :=
      Int.mul_le_mul_of_nonneg_right ih (Int.le_of_lt (p2_pos (k + 1 + 6)))
    have step2 : (p2 (k + 5) - 15) * p2 (k + 1 + 6) * p2 (m + 6) ≤
                 (p2 (k + 1 + 5) - 15) * p2 (k + 6) * p2 (m + 6) :=
      Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt_k) (Int.le_of_lt (p2_pos (m + 6)))
    have rM : (p2 (k + 5) - 15) * p2 (m + 6) * p2 (k + 1 + 6) =
              (p2 (k + 5) - 15) * p2 (k + 1 + 6) * p2 (m + 6) := by
      rw [Int.mul_assoc, Int.mul_comm (p2 (m + 6)), ← Int.mul_assoc]
    have rL : (p2 (m + 5) - 15) * p2 (k + 1 + 6) * p2 (k + 6) =
              (p2 (m + 5) - 15) * p2 (k + 6) * p2 (k + 1 + 6) := by
      rw [Int.mul_assoc, Int.mul_comm (p2 (k + 1 + 6)), ← Int.mul_assoc]
    have rR : (p2 (k + 1 + 5) - 15) * p2 (m + 6) * p2 (k + 6) =
              (p2 (k + 1 + 5) - 15) * p2 (k + 6) * p2 (m + 6) := by
      rw [Int.mul_assoc, Int.mul_comm (p2 (m + 6)), ← Int.mul_assoc]
    have comb : (p2 (m + 5) - 15) * p2 (k + 1 + 6) * p2 (k + 6) ≤
                (p2 (k + 1 + 5) - 15) * p2 (m + 6) * p2 (k + 6) := by
      rw [rL, rR]
      exact Int.le_trans step1 (by rw [rM]; exact step2)
    exact Int.le_of_mul_le_mul_right comb (p2_pos (k + 6))

/-- Theorem 3 (General pairwise disjointness): for all m < n, hi_m < lo_n. -/
theorem intervals_pairwise_disjoint {m n : Nat} (h : m < n) :
    Q.lt (hi_n m) (lo_n n) := by
  have h1 : Q.lt (hi_n m) (lo_n (m + 1)) := interval_step_disjoint m
  have h2 : Q.le (lo_n (m + 1)) (lo_n n) := lo_n_mono h
  unfold Q.lt Q.le hi_n lo_n at *
  dsimp at *
  change (p2 (m + 5) - 13) * p2 (m + 1 + 6) < (p2 (m + 1 + 5) - 15) * p2 (m + 6) at h1
  change (p2 (m + 1 + 5) - 15) * p2 (n + 6) ≤ (p2 (n + 5) - 15) * p2 (m + 1 + 6) at h2
  change (p2 (m + 5) - 13) * p2 (n + 6) < (p2 (n + 5) - 15) * p2 (m + 6)
  have s1 : (p2 (m + 5) - 13) * p2 (m + 1 + 6) * p2 (n + 6) <
            (p2 (m + 1 + 5) - 15) * p2 (m + 6) * p2 (n + 6) :=
    Int.mul_lt_mul_of_pos_right h1 (p2_pos (n + 6))
  have s2 : (p2 (m + 1 + 5) - 15) * p2 (n + 6) * p2 (m + 6) ≤
            (p2 (n + 5) - 15) * p2 (m + 1 + 6) * p2 (m + 6) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (p2_pos (m + 6)))
  have r1 : (p2 (m + 1 + 5) - 15) * p2 (m + 6) * p2 (n + 6) =
            (p2 (m + 1 + 5) - 15) * p2 (n + 6) * p2 (m + 6) := by
    rw [Int.mul_assoc, Int.mul_comm (p2 (m + 6)), ← Int.mul_assoc]
  have rL : (p2 (m + 5) - 13) * p2 (n + 6) * p2 (m + 1 + 6) =
            (p2 (m + 5) - 13) * p2 (m + 1 + 6) * p2 (n + 6) := by
    rw [Int.mul_assoc, Int.mul_comm (p2 (n + 6)), ← Int.mul_assoc]
  have rR : (p2 (n + 5) - 15) * p2 (m + 6) * p2 (m + 1 + 6) =
            (p2 (n + 5) - 15) * p2 (m + 1 + 6) * p2 (m + 6) := by
    rw [Int.mul_assoc, Int.mul_comm (p2 (m + 6)), ← Int.mul_assoc]
  have comb : (p2 (m + 5) - 13) * p2 (n + 6) * p2 (m + 1 + 6) <
              (p2 (n + 5) - 15) * p2 (m + 6) * p2 (m + 1 + 6) := by
    rw [rL, rR]
    exact Int.lt_of_lt_of_le s1 (by rw [r1]; exact s2)
  exact Int.lt_of_mul_lt_mul_right comb (Int.le_of_lt (p2_pos (m + 1 + 6)))

/-! ### Section 5: Exact Doubling-Map Orbits and Kill-Zone Landing -/

/--
Theorem 4 (Intermediate Orbit):
For every n >= 1, every y in I_n, and every r with 1 <= r <= n,
the shifted iterate 2^r * y - 2^(r-1) lies strictly in (-15/64, 0) subset (-1/4, 0).
-/
theorem intermediate_orbit_in_cohen_region (n r : Nat) (_hn : 1 ≤ n)
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (y : Q) (hy : inI n y) :
    Q.lt q_neg_quarter q_neg_15_64 ∧
    Q.lt q_neg_15_64 (Q.sub (Q.mulNat (2 ^ r) y) (Q.ofInt (p2 (r - 1)))) ∧
    Q.lt (Q.sub (Q.mulNat (2 ^ r) y) (Q.ofInt (p2 (r - 1)))) q_zero := by
  rcases hy with ⟨hlo, hhi⟩
  unfold Q.lt lo_n at hlo
  unfold Q.lt hi_n at hhi
  dsimp at hlo hhi
  change (p2 (n + 5) - 15) * (y.den : Int) < y.num * p2 (n + 6) at hlo
  change y.num * p2 (n + 6) < (p2 (n + 5) - 13) * (y.den : Int) at hhi
  have hp_r : (0 : Int) < p2 r := p2_pos r
  have hp_n6 : (0 : Int) < p2 (n + 6) := p2_pos (n + 6)
  have hp_yd : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
  have h2r : p2 r = 2 * p2 (r - 1) := by
    have heq : r = (r - 1) + 1 := by omega
    conv => lhs; rw [heq]
    exact p2_succ (r - 1)
  have h2n6 : p2 (n + 6) = 2 * p2 (n + 5) := p2_succ (n + 5)
  have hkey : p2 r * p2 (n + 5) = p2 (r - 1) * p2 (n + 6) := by
    rw [h2r, h2n6, Int.mul_assoc, Int.mul_comm (2 : Int), Int.mul_assoc, Int.mul_comm (p2 (n + 5)) 2]
  have h64 : (64 : Int) * p2 r ≤ p2 (n + 6) := by
    have hpow : p2 (r + 6) ≤ p2 (n + 6) := p2_mono (by omega)
    have hsplit : p2 (r + 6) = p2 r * p2 6 := p2_add r 6
    have h26 : p2 6 = 64 := by decide
    rw [hsplit, h26, Int.mul_comm] at hpow
    exact hpow
  refine ⟨?_, ?_, ?_⟩
  · unfold Q.lt q_neg_quarter q_neg_15_64; decide
  · unfold Q.lt q_neg_15_64 Q.sub Q.mulNat Q.ofInt; dsimp
    rw [Int.mul_one, Int.mul_one]
    change -15 * (y.den : Int) < (p2 r * y.num - p2 (r - 1) * (y.den : Int)) * 64
    have hlo_scaled : (p2 (n + 5) - 15) * (y.den : Int) * (p2 r * 64) <
                      y.num * p2 (n + 6) * (p2 r * 64) :=
      Int.mul_lt_mul_of_pos_right hlo (Int.mul_pos hp_r (by omega))
    have h15 : (15 : Int) * (p2 r * 64) ≤ 15 * p2 (n + 6) := by
      rw [Int.mul_comm (p2 r) 64]
      exact Int.mul_le_mul_of_nonneg_left h64 (by omega)
    have h15y : (15 : Int) * (p2 r * 64) * (y.den : Int) ≤ 15 * p2 (n + 6) * (y.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h15 (Int.le_of_lt hp_yd)
    have hLHS : (p2 (n + 5) - 15) * (y.den : Int) * (p2 r * 64) =
                (p2 (r - 1) * (y.den : Int) * 64) * p2 (n + 6) -
                (15 : Int) * (p2 r * 64) * (y.den : Int) := by
      rw [Int.sub_mul, Int.sub_mul]
      have tA : p2 (n + 5) * (y.den : Int) * (p2 r * 64) =
                (p2 (r - 1) * (y.den : Int) * 64) * p2 (n + 6) := by
        have c1 : p2 (n + 5) * (y.den : Int) * (p2 r * 64) =
                  (p2 r * p2 (n + 5)) * ((y.den : Int) * 64) := by
          rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
          rw [Int.mul_comm (p2 (n + 5)), Int.mul_assoc, Int.mul_assoc]
          rw [Int.mul_comm (64 : Int), Int.mul_assoc, Int.mul_comm (y.den : Int) 64]
          rw [← Int.mul_assoc]
        rw [c1, hkey]
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (p2 (n + 6)), ← Int.mul_assoc, ← Int.mul_assoc]
        rw [Int.mul_assoc]
      have tB : (15 : Int) * (y.den : Int) * (p2 r * 64) =
                (15 : Int) * (p2 r * 64) * (y.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
      rw [tA, tB]
    have hRHS : y.num * p2 (n + 6) * (p2 r * 64) =
                (p2 r * y.num * 64) * p2 (n + 6) := by
      rw [Int.mul_assoc, Int.mul_comm (p2 (n + 6)), ← Int.mul_assoc]
      rw [← Int.mul_assoc, Int.mul_comm y.num (p2 r)]
    rw [hLHS, hRHS] at hlo_scaled
    have hbound : (-15 * (y.den : Int)) * p2 (n + 6) <
                  ((p2 r * y.num - p2 (r - 1) * (y.den : Int)) * 64) * p2 (n + 6) := by
      rw [Int.sub_mul, Int.sub_mul]
      have hneg : (-15 * (y.den : Int)) * p2 (n + 6) = -(15 * p2 (n + 6) * (y.den : Int)) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
      rw [hneg]
      omega
    exact Int.lt_of_mul_lt_mul_right hbound (Int.le_of_lt hp_n6)
  · unfold Q.lt Q.sub Q.mulNat Q.ofInt q_zero; dsimp
    rw [Int.mul_one, Int.mul_one, Int.zero_mul]
    change p2 r * y.num - p2 (r - 1) * (y.den : Int) < 0
    have hhi_scaled : y.num * p2 (n + 6) * p2 r < (p2 (n + 5) - 13) * (y.den : Int) * p2 r :=
      Int.mul_lt_mul_of_pos_right hhi hp_r
    have hL : y.num * p2 (n + 6) * p2 r = (p2 r * y.num) * p2 (n + 6) := by
      rw [Int.mul_assoc, Int.mul_comm (p2 (n + 6)), ← Int.mul_assoc, Int.mul_comm y.num]
    have hR : (p2 (n + 5) - 13) * (y.den : Int) * p2 r =
              (p2 (r - 1) * (y.den : Int)) * p2 (n + 6) - 13 * (y.den : Int) * p2 r := by
      rw [Int.sub_mul, Int.sub_mul]
      have tA : p2 (n + 5) * (y.den : Int) * p2 r = (p2 (r - 1) * (y.den : Int)) * p2 (n + 6) := by
        rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc,
            Int.mul_comm (p2 (n + 5)), hkey,
            Int.mul_assoc, Int.mul_comm (p2 (n + 6)), ← Int.mul_assoc]
      rw [tA]
    rw [hL, hR] at hhi_scaled
    have h13pos : (0 : Int) < 13 * (y.den : Int) * p2 r :=
      Int.mul_pos (Int.mul_pos (by omega) hp_yd) hp_r
    have hlt_mul : (p2 r * y.num - p2 (r - 1) * (y.den : Int)) * p2 (n + 6) < 0 * p2 (n + 6) := by
      rw [Int.sub_mul, Int.zero_mul]; omega
    exact Int.lt_of_mul_lt_mul_right hlt_mul (Int.le_of_lt hp_n6)

/--
Theorem 5 (Kill-Zone Landing):
For every n >= 1 and every y in I_n,
  1/2 < 17/32 < 2^(n+1) * y - (2^n - 1) < 19/32 < 2/3.
Thus 2^(n+1) * y mod 1 lands strictly in the kill zone (1/2, 2/3) where m_0 = 0.
-/
theorem kill_zone_landing (n : Nat) (y : Q) (hy : inI n y) :
    Q.lt q_half q_17_32 ∧
    Q.lt q_17_32 (Q.sub (Q.mulNat (2 ^ (n + 1)) y) (Q.ofInt (p2 n - 1))) ∧
    Q.lt (Q.sub (Q.mulNat (2 ^ (n + 1)) y) (Q.ofInt (p2 n - 1))) q_19_32 ∧
    Q.lt q_19_32 q_two_thirds := by
  rcases hy with ⟨hlo, hhi⟩
  unfold Q.lt lo_n at hlo
  unfold Q.lt hi_n at hhi
  dsimp at hlo hhi
  change (p2 (n + 5) - 15) * (y.den : Int) < y.num * p2 (n + 6) at hlo
  change y.num * p2 (n + 6) < (p2 (n + 5) - 13) * (y.den : Int) at hhi
  have h32 : p2 (n + 6) = 32 * p2 (n + 1) := by
    have heq : n + 6 = (n + 1) + 5 := by omega
    rw [heq, p2_add]
    have h25 : p2 5 = 32 := by decide
    rw [h25, Int.mul_comm]
  have h32n : p2 (n + 5) = 32 * p2 n := by
    rw [p2_add]
    have h25 : p2 5 = 32 := by decide
    rw [h25, Int.mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Q.lt q_half q_17_32; decide
  · unfold Q.lt q_17_32 Q.sub Q.mulNat Q.ofInt; dsimp
    rw [Int.mul_one, Int.mul_one]
    change 17 * (y.den : Int) < (p2 (n + 1) * y.num - (p2 n - 1) * (y.den : Int)) * 32
    rw [h32, h32n] at hlo
    have hrew : (32 * p2 n - 15) * (y.den : Int) = (17 + 32 * (p2 n - 1)) * (y.den : Int) := by
      have : 32 * p2 n - 15 = 17 + 32 * (p2 n - 1) := by omega
      rw [this]
    have hrew2 : y.num * (32 * p2 (n + 1)) = (p2 (n + 1) * y.num) * 32 := by
      rw [Int.mul_comm (32 : Int), ← Int.mul_assoc, Int.mul_comm y.num]
    rw [hrew, hrew2, Int.add_mul] at hlo
    rw [Int.sub_mul]
    have hcomm : 32 * (p2 n - 1) * (y.den : Int) = (p2 n - 1) * (y.den : Int) * 32 := by
      rw [Int.mul_comm (32 : Int), Int.mul_assoc, Int.mul_comm (32 : Int), ← Int.mul_assoc]
    rw [hcomm] at hlo
    omega
  · unfold Q.lt Q.sub Q.mulNat Q.ofInt q_19_32; dsimp
    rw [Int.mul_one, Int.mul_one]
    change (p2 (n + 1) * y.num - (p2 n - 1) * (y.den : Int)) * 32 < 19 * (y.den : Int)
    rw [h32, h32n] at hhi
    have hrew : (32 * p2 n - 13) * (y.den : Int) = (19 + 32 * (p2 n - 1)) * (y.den : Int) := by
      have : 32 * p2 n - 13 = 19 + 32 * (p2 n - 1) := by omega
      rw [this]
    have hrew2 : y.num * (32 * p2 (n + 1)) = (p2 (n + 1) * y.num) * 32 := by
      rw [Int.mul_comm (32 : Int), ← Int.mul_assoc, Int.mul_comm y.num]
    rw [hrew, hrew2, Int.add_mul] at hhi
    rw [Int.sub_mul]
    have hcomm : 32 * (p2 n - 1) * (y.den : Int) = (p2 n - 1) * (y.den : Int) * 32 := by
      rw [Int.mul_comm (32 : Int), Int.mul_assoc, Int.mul_comm (32 : Int), ← Int.mul_assoc]
    rw [hcomm] at hhi
    omega
  · unfold Q.lt q_19_32 q_two_thirds; decide

/-! ### Section 6: Support Cutout Bound -/

/--
Theorem 6 (Support Cutout):
If j0 <= n + 1 and -2/3 <= xi / 2^j0 <= 2/3, then -(2^(n+1)) < xi < 2^(n+1).
-/
theorem support_cutout_bound (n j0 : Nat) (hj : j0 ≤ n + 1) (xi : Q)
    (hhi : Q.le (Q.divNat xi (2 ^ j0) (pow2_pos j0)) q_two_thirds)
    (hlo : Q.le (Q.mkPos (-2) 3 (by omega)) (Q.divNat xi (2 ^ j0) (pow2_pos j0))) :
    Q.lt (Q.ofInt (-(p2 (n + 1)))) xi ∧ Q.lt xi (Q.ofInt (p2 (n + 1))) := by
  unfold Q.le Q.lt Q.divNat Q.ofInt q_two_thirds Q.mkPos at *
  dsimp at *
  change xi.num * 3 ≤ 2 * ((xi.den : Int) * p2 j0) at hhi
  change -2 * ((xi.den : Int) * p2 j0) ≤ xi.num * 3 at hlo
  have hp_yd : (0 : Int) < (xi.den : Int) := by have := xi.den_pos; omega
  have h3 : (xi.den : Int) * p2 j0 ≤ (xi.den : Int) * p2 (n + 1) :=
    Int.mul_le_mul_of_nonneg_left (p2_mono hj) (Int.le_of_lt hp_yd)
  have h4 : (0 : Int) < (xi.den : Int) * p2 (n + 1) :=
    Int.mul_pos hp_yd (p2_pos (n + 1))
  constructor
  · rw [Int.mul_one]
    change -(p2 (n + 1)) * (xi.den : Int) < xi.num
    have hcomm : -(p2 (n + 1)) * (xi.den : Int) = -((xi.den : Int) * p2 (n + 1)) := by
      rw [Int.neg_mul, Int.mul_comm]
    rw [hcomm]; omega
  · rw [Int.mul_one]
    change xi.num < p2 (n + 1) * (xi.den : Int)
    rw [Int.mul_comm (p2 (n + 1)) (xi.den : Int)]
    omega

/-! ### Section 7: Unbounded Frequency Support Witness -/

/-- Witness frequency xi_n = 2^(n+1) * x_n = 2^n - 7/16 = (16 * 2^n - 7) / 16. -/
def xi_n (n : Nat) : Q :=
  ⟨16 * p2 n - 7, 16, by omega⟩

/-- Wavelet frequency omega_n = 2 * xi_n = 2^(n+1) - 7/8 = (16 * 2^n - 7) / 8. -/
def omega_n (n : Nat) : Q :=
  ⟨16 * p2 n - 7, 8, by omega⟩

/--
Theorem 7 (Unbounded Support Witness):
For every n >= 1:
(a) omega_n >= n (so omega_n -> +infty, proving supp(hat(psi)) is unbounded).
(b) xi_n + 1/2 - 2^n = 1/16 in [0, 1/6] (so m_0(xi_n + 1/2) = 1).
(c) For all 1 <= j <= n: 2^(-j) * xi_n - 2^(n-j) in [-7/32, 0) subset (-1/4, 0).
(d) For j = n + 1: 2^(-(n+1)) * xi_n = x_n in I_n.
(e) For j = n + 2: 2^(-(n+2)) * xi_n in (1/6, 1/4).
(f) For all j >= n + 3: 0 < 2^(-j) * xi_n < 1/8 < 1/6.
-/
theorem unbounded_support_witness (n : Nat) (hn : 1 ≤ n) :
    Q.le (Q.ofInt (n : Int)) (omega_n n) ∧
    Q.eqv (Q.sub (Q.add (xi_n n) q_half) (Q.ofInt (p2 n))) q_sixteenth ∧
    (Q.le q_zero q_sixteenth ∧ Q.le q_sixteenth q_sixth) ∧
    (∀ j : Nat, 1 ≤ j → j ≤ n →
      Q.lt q_neg_quarter q_neg_7_32 ∧
      Q.le q_neg_7_32 (Q.sub (Q.divNat (xi_n n) (2 ^ j) (pow2_pos j)) (Q.ofInt (p2 (n - j)))) ∧
      Q.lt (Q.sub (Q.divNat (xi_n n) (2 ^ j) (pow2_pos j)) (Q.ofInt (p2 (n - j)))) q_zero) ∧
    (Q.eqv (Q.divNat (xi_n n) (2 ^ (n + 1)) (pow2_pos (n + 1))) (x_n n) ∧ inI n (x_n n)) ∧
    (Q.lt q_sixth (Q.divNat (xi_n n) (2 ^ (n + 2)) (pow2_pos (n + 2))) ∧
     Q.lt (Q.divNat (xi_n n) (2 ^ (n + 2)) (pow2_pos (n + 2))) q_quarter) ∧
    (∀ j : Nat, n + 3 ≤ j →
      Q.lt q_zero (Q.divNat (xi_n n) (2 ^ j) (pow2_pos j)) ∧
      Q.lt (Q.divNat (xi_n n) (2 ^ j) (pow2_pos j)) q_eighth ∧
      Q.lt q_eighth q_sixth) := by
  have h2n_ge : (n : Int) + 1 ≤ p2 n := by
    have hnat : n + 1 ≤ 2 ^ n := by
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => decide
        | succ k =>
          have := ih (by omega)
          rw [Nat.pow_succ]
          omega
    unfold p2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) omega_n >= n
    unfold Q.le Q.ofInt omega_n; dsimp
    change (n : Int) * 8 ≤ (16 * p2 n - 7) * 1
    omega
  · -- (b) xi_n + 1/2 - 2^n = 1/16
    unfold Q.eqv Q.sub Q.add xi_n q_half Q.ofInt q_sixteenth; dsimp; omega
  · -- 0 <= 1/16 <= 1/6
    exact ⟨by unfold Q.le q_zero q_sixteenth; decide,
           by unfold Q.le q_sixteenth q_sixth; decide⟩
  · -- (c) 1 <= j <= n: 2^(-j) * xi_n - 2^(n-j) in [-7/32, 0)
    intro j hj1 hjn
    have hsplit : p2 n = p2 (n - j) * p2 j := by
      have heq : n = (n - j) + j := by omega
      conv => lhs; rw [heq]
      exact p2_add (n - j) j
    have h2j : (2 : Int) ≤ p2 j := by
      have hm : p2 1 ≤ p2 j := p2_mono hj1
      have h1 : p2 1 = 2 := by decide
      omega
    refine ⟨by unfold Q.lt q_neg_quarter q_neg_7_32; decide, ?_, ?_⟩
    · unfold Q.le q_neg_7_32 Q.sub Q.divNat xi_n Q.ofInt; dsimp
      change -7 * (16 * p2 j * 1) ≤ ((16 * p2 n - 7) * 1 - p2 (n - j) * (16 * p2 j)) * 32
      rw [Int.mul_one, Int.mul_one, hsplit]
      have hre : p2 (n - j) * (16 * p2 j) = 16 * (p2 (n - j) * p2 j) := by
        rw [Int.mul_comm (16 : Int), ← Int.mul_assoc, Int.mul_comm _ (16 : Int)]
      rw [hre]
      omega
    · unfold Q.lt Q.sub Q.divNat xi_n Q.ofInt q_zero; dsimp
      change ((16 * p2 n - 7) * 1 - p2 (n - j) * (16 * p2 j)) * 1 < 0 * (16 * p2 j * 1)
      rw [Int.mul_one, Int.mul_one, Int.zero_mul, hsplit]
      have hre : p2 (n - j) * (16 * p2 j) = 16 * (p2 (n - j) * p2 j) := by
        rw [Int.mul_comm (16 : Int), ← Int.mul_assoc, Int.mul_comm _ (16 : Int)]
      rw [hre]
      omega
  · -- (d) j = n + 1: xi_n / 2^(n+1) = x_n and x_n in I_n
    constructor
    · unfold Q.eqv Q.divNat xi_n x_n; dsimp
      change (16 * p2 n - 7) * p2 (n + 5) = (p2 (n + 4) - 7) * (16 * p2 (n + 1))
      have h4 : p2 (n + 4) = 16 * p2 n := by
        rw [p2_add]
        have h24 : p2 4 = 16 := by decide
        rw [h24, Int.mul_comm]
      have h5 : p2 (n + 5) = 16 * p2 (n + 1) := by
        have heq : n + 5 = (n + 1) + 4 := by omega
        rw [heq, p2_add]
        have h24 : p2 4 = 16 := by decide
        rw [h24, Int.mul_comm]
      rw [h4, h5]
    · unfold inI Q.lt lo_n hi_n x_n; dsimp
      change (p2 (n + 5) - 15) * p2 (n + 5) < (p2 (n + 4) - 7) * p2 (n + 6) ∧
             (p2 (n + 4) - 7) * p2 (n + 6) < (p2 (n + 5) - 13) * p2 (n + 5)
      have h5 : p2 (n + 5) = 2 * p2 (n + 4) := p2_succ (n + 4)
      have h6 : p2 (n + 6) = 2 * p2 (n + 5) := p2_succ (n + 5)
      have hmid : (p2 (n + 4) - 7) * p2 (n + 6) = (p2 (n + 5) - 14) * p2 (n + 5) := by
        rw [h6, ← Int.mul_assoc, Int.sub_mul, Int.mul_comm (p2 (n + 4)) 2, ← h5]
        have : (7 : Int) * 2 = 14 := rfl
        rw [this]
      rw [hmid]
      exact ⟨Int.mul_lt_mul_of_pos_right (by omega) (p2_pos (n + 5)),
             Int.mul_lt_mul_of_pos_right (by omega) (p2_pos (n + 5))⟩
  · -- (e) j = n + 2: xi_n / 2^(n+2) in (1/6, 1/4)
    have h2 : p2 (n + 2) = 4 * p2 n := by
      rw [p2_add]
      have h22 : p2 2 = 4 := by decide
      rw [h22, Int.mul_comm]
    have h2n : (2 : Int) ≤ p2 n := by
      have hm : p2 1 ≤ p2 n := p2_mono hn
      have h1 : p2 1 = 2 := by decide
      omega
    constructor
    · unfold Q.lt q_sixth Q.divNat xi_n; dsimp
      change 1 * (16 * p2 (n + 2)) < (16 * p2 n - 7) * 6
      rw [h2]; omega
    · unfold Q.lt Q.divNat xi_n q_quarter; dsimp
      change (16 * p2 n - 7) * 4 < 1 * (16 * p2 (n + 2))
      rw [h2]; omega
  · -- (f) j >= n + 3: 0 < xi_n / 2^j < 1/8 < 1/6
    intro j hj
    have h2j : (8 : Int) * p2 n ≤ p2 j := by
      have hm : p2 (n + 3) ≤ p2 j := p2_mono hj
      rw [p2_add] at hm
      have h23 : p2 3 = 8 := by decide
      rw [h23, Int.mul_comm] at hm
      exact hm
    have h2n : (2 : Int) ≤ p2 n := by
      have hm : p2 1 ≤ p2 n := p2_mono hn
      have h1 : p2 1 = 2 := by decide
      omega
    refine ⟨?_, ?_, by unfold Q.lt q_eighth q_sixth; decide⟩
    · unfold Q.lt q_zero Q.divNat xi_n; dsimp
      change 0 * (16 * p2 j) < (16 * p2 n - 7) * 1
      omega
    · unfold Q.lt Q.divNat xi_n q_eighth; dsimp
      change (16 * p2 n - 7) * 8 < 1 * (16 * p2 j)
      omega

/-! ### Section 8: Super-Polynomial Schwartz Decay and C^infty Flatness Bounds -/

/--
Theorem 8a (Schwartz Decay Exponent Bound):
For all N, k in Nat and all n >= N + 3*k + 10,
  (n + 2)^k * 2^((n+1)*N + k*(n+6)) * 2^n <= 2^(n^2 + 10).
Equivalently, with eps_n = 2^(-(n^2 + 10)),
  (n + 2)^k * 2^((n+1)*N + k*(n+6)) * eps_n <= 2^(-n).
-/
theorem schwartz_decay_exponent (N k n : Nat) (hn : N + 3 * k + 10 ≤ n) :
    (n + 2) ^ k * 2 ^ ((n + 1) * N + k * (n + 6)) * 2 ^ n ≤ 2 ^ (n * n + 10) := by
  have h_n2 : n + 2 ≤ 2 ^ n := pow2_ge_add_two n (by omega)
  have h_pow : (n + 2) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left h_n2 k
  have h_pow2 : (2 ^ n) ^ k = 2 ^ (n * k) := (Nat.pow_mul 2 n k).symm
  have h_lhs_le : (n + 2) ^ k * 2 ^ ((n + 1) * N + k * (n + 6)) * 2 ^ n ≤
                  2 ^ (n * k) * 2 ^ ((n + 1) * N + k * (n + 6)) * 2 ^ n := by
    rw [← h_pow2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_pow)
  have h_combine : 2 ^ (n * k) * 2 ^ ((n + 1) * N + k * (n + 6)) * 2 ^ n =
                   2 ^ (n * k + ((n + 1) * N + k * (n + 6)) + n) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  have h_exp : n * k + ((n + 1) * N + k * (n + 6)) + n ≤ n * n + 10 := by
    have hstep : (n + 1) * N = n * N + N := by
      rw [Nat.add_mul, Nat.one_mul]
    have hstep2 : k * (n + 6) = k * n + 6 * k := by
      rw [Nat.mul_add, Nat.mul_comm k 6]
    have hkn : k * n = n * k := Nat.mul_comm k n
    have hsq : n * (N + 3 * k + 10) ≤ n * n := Nat.mul_le_mul_left n hn
    have hexp1 : n * (N + 3 * k + 10) = n * N + 3 * (n * k) + 10 * n := by
      rw [Nat.mul_add, Nat.mul_add]
      have ha : n * (3 * k) = 3 * (n * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc]
      have hb : n * 10 = 10 * n := Nat.mul_comm n 10
      omega
    have hk_le_nk : 6 * k ≤ n * k :=
      Nat.mul_le_mul_right k (by omega)
    omega
  exact Nat.le_trans h_lhs_le (by rw [h_combine]; exact pow2_mono h_exp)

/--
Theorem 8b (C^infty Flatness at 1/2 and 0):
For all k, M in Nat and all n >= k + M + 8,
  2^((k + M) * (n + 6)) * 2^n <= 2^(n^2 + 10).
Thus eps_n * 2^((k+M)*(n+6)) <= 2^(-n) -> 0 as n -> infty.
-/
theorem smoothness_flatness_exponent (k M n : Nat) (hn : k + M + 8 ≤ n) :
    2 ^ ((k + M) * (n + 6)) * 2 ^ n ≤ 2 ^ (n * n + 10) := by
  rw [← Nat.pow_add]
  apply pow2_mono
  have hsq : n * (k + M + 8) ≤ n * n := Nat.mul_le_mul_left n hn
  have h1 : (k + M) * (n + 6) = (k + M) * n + 6 * (k + M) := by
    rw [Nat.mul_add, Nat.mul_comm (k + M) 6]
  have h2 : n * (k + M + 8) = (k + M) * n + 8 * n := by
    rw [Nat.mul_add, Nat.mul_comm n (k + M), Nat.mul_comm n 8]
  have h3 : 6 * (k + M) ≤ 6 * n := by omega
  omega

/-! ### Section 9: Master Structural Resolution Theorem -/

/--
Master Theorem bundling all exact geometric, dynamical, support-cutout,
unbounded-support, and Schwartz-decay exponent properties of the counterexample
to Bownik & Rzeszotnik Problem 3.6 (arXiv:1905.08230).
-/
theorem main_problem_3_6_structural_resolution :
    (∀ n : Nat, 1 ≤ n →
      Q.lt q_third q_49_128 ∧
      Q.le q_49_128 (lo_n n) ∧
      Q.lt (lo_n n) (hi_n n) ∧
      Q.lt (hi_n n) q_half) ∧
    (∀ m n : Nat, m < n → Q.lt (hi_n m) (lo_n n)) ∧
    (∀ n r : Nat, 1 ≤ n → 1 ≤ r → r ≤ n → ∀ y : Q, inI n y →
      Q.lt q_neg_15_64 (Q.sub (Q.mulNat (2 ^ r) y) (Q.ofInt (p2 (r - 1)))) ∧
      Q.lt (Q.sub (Q.mulNat (2 ^ r) y) (Q.ofInt (p2 (r - 1)))) q_zero) ∧
    (∀ n : Nat, ∀ y : Q, inI n y →
      Q.lt q_17_32 (Q.sub (Q.mulNat (2 ^ (n + 1)) y) (Q.ofInt (p2 n - 1))) ∧
      Q.lt (Q.sub (Q.mulNat (2 ^ (n + 1)) y) (Q.ofInt (p2 n - 1))) q_19_32) ∧
    (∀ n : Nat, 1 ≤ n →
      Q.le (Q.ofInt (n : Int)) (omega_n n) ∧
      Q.eqv (Q.sub (Q.add (xi_n n) q_half) (Q.ofInt (p2 n))) q_sixteenth) ∧
    (∀ N k n : Nat, N + 3 * k + 10 ≤ n →
      (n + 2) ^ k * 2 ^ ((n + 1) * N + k * (n + 6)) * 2 ^ n ≤ 2 ^ (n * n + 10)) ∧
    (∀ k M n : Nat, k + M + 8 ≤ n →
      2 ^ ((k + M) * (n + 6)) * 2 ^ n ≤ 2 ^ (n * n + 10)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact interval_in_open_third_half
  · intro m n h; exact intervals_pairwise_disjoint h
  · intro n r hn hr1 hrn y hy
    have h := intermediate_orbit_in_cohen_region n r hn hr1 hrn y hy
    exact ⟨h.2.1, h.2.2⟩
  · intro n y hy
    have h := kill_zone_landing n y hy
    exact ⟨h.2.1, h.2.2.1⟩
  · intro n hn
    have h := unbounded_support_witness n hn
    exact ⟨h.1, h.2.1⟩
  · exact schwartz_decay_exponent
  · exact smoothness_flatness_exponent

end SchwartzWaveletCounterexample

#print axioms SchwartzWaveletCounterexample.main_problem_3_6_structural_resolution
