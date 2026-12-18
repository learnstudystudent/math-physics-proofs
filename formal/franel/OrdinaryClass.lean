import OrdinaryGeneral

/-!
Natural exponents for ordinary binomial polynomials.
Each row and each infinite tail is classified, with no inputs other
than the displayed inequalities on the parameters.
-/
namespace Ordinary
open Finset Polynomial

def Good (m n : ℕ) : Prop := ∀ j : ℕ, 0 ≤ (delta m n).coeff j

theorem row1 {m : ℕ} (hm : 0 < m) : Good m 1 := by
  have hf : F m 0 = 1 := by
    unfold F
    rw [← Nat.range_succ_eq_Icc_zero]
    simp [← C_mul_X_pow_eq_monomial]
  have he : F m 1 = 1+X := by
    unfold F
    rw [← Nat.range_succ_eq_Icc_zero]
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]
  have hg : F m 2 = 1+C ((2:ℤ)^m) * X + X^2 := by
    unfold F
    rw [← Nat.range_succ_eq_Icc_zero]
    norm_num [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial,Nat.choose]
  have ht : 2 ≤ (2:ℤ)^m := by
    have h := pow_le_pow_right₀ (show 1 ≤ (2:ℤ) by norm_num) hm
    simpa using h
  have hmono : delta m 1 = C ((2:ℤ)^m-2) * X^1 := by
    change F m 0 * F m 2 - F m 1 ^ 2 = _
    rw [hf,he,hg,map_sub,map_ofNat]
    ring
  intro j
  rw [hmono,coeff_C_mul_X_pow]
  split <;> omega

theorem cubic_bad (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 8) :
    (delta 3 n).coeff 2 < 0 := by
  have ht : (2:ℤ) ≤ n := by exact_mod_cast hn
  have hv : (n:ℤ) ≤ 8 := by exact_mod_cast hu
  have hp : (n:ℤ)^2-9*n+6 < 0 := by nlinarith
  have hh : 0 < (n:ℤ)-1 := by linarith
  have hm : 0 < 3*(n:ℤ)*((n:ℤ)-1) := by positivity
  have hf := mul_neg_of_pos_of_neg hm hp
  rw [← Franel.at_two n hn] at hf
  change (Franel.F (n-1) * Franel.F (n+1) - Franel.F n ^ 2).coeff 2 < 0
  linarith only [hf]

theorem squares (n j : ℕ) (hn : 0 < n) :
    let t := (delta 2 n).coeff j
    0 ≤ t ∧ (0 < t ↔ 0 < j ∧ j < 2*n ∧ ¬ (n = 2 ∧ j = 2)) ∧
      (t = 0 ↔ j = 0 ∨ 2*n ≤ j ∨ n = 2 ∧ j = 2) :=
  OrdinarySquare.square n j hn

theorem cubes (n j : ℕ) (hn : 9 ≤ n) :
    let t := (delta 3 n).coeff j
    0 ≤ t ∧ (0 < t ↔ 0 < j ∧ j < 2*n) ∧ (t = 0 ↔ j = 0 ∨ 2*n ≤ j) :=
  Franel.franel n j hn

theorem rows (m n : ℕ) (hn : 0 < n) :
    Good m n ↔ (0 < m ∧ n = 1) ∨ m = 1 ∨ m = 2 ∨ (m = 3 ∧ 9 ≤ n) := by
  constructor
  · intro h
    have hl : 0 < m := by
      by_contra bad
      have hh := h n
      rw [show m = 0 by omega,zero_power n hn] at hh
      norm_num at hh
    by_cases hn1 : n = 1
    · exact .inl ⟨hl,hn1⟩
    have hu : m ≤ 3 := by
      by_contra bad
      exact (high_powers m n (by omega) (by omega)).not_ge (h 2)
    by_cases hc : m = 3 ∧ n ≤ 8
    · have h2 := h 2
      rw [hc.1] at h2
      exact ((cubic_bad n (by omega) hc.2).not_ge h2).elim
    omega
  · rintro (⟨hm,rfl⟩ | rfl | rfl | ⟨rfl,hn9⟩)
    · exact row1 hm
    · intro j
      simp [first_power n hn]
    · intro j
      exact (squares n j hn).1
    · intro j
      exact (cubes n j hn9).1

theorem tails (m s : ℕ) :
    Tail m s ↔ m = 1 ∨ m = 2 ∨ (m = 3 ∧ 8 ≤ s) := by
  constructor
  · intro h
    have hg : Good m (s+2) := fun j => h (s+2) j (by omega)
    have hh := (rows m (s+2) (by omega)).mp hg
    by_cases h8 : s < 8
    · have he := (rows m 8 (by decide)).mp (fun j => h 8 j h8)
      omega
    omega
  · intro h n j hn
    exact (rows m n (by omega)).mpr (by omega) j

/-- Direct polynomial version using a lower bound on the leftmost row. -/
theorem classification (m s : ℕ) :
    (∀ r j : ℕ, s ≤ r → 0 ≤ (F m r * F m (r+2) - F m (r+1)^2).coeff j) ↔
      m = 1 ∨ m = 2 ∨ (m = 3 ∧ 8 ≤ s) := by
  rw [← tails]
  constructor
  · intro h n j hn
    have h' := h (n-1) j (by omega)
    unfold delta
    rwa [show n-1+2=n+1 by omega,show n-1+1=n by omega] at h'
  · intro h r j hr
    exact h (r+1) j (by omega)

end Ordinary

#print Ordinary.F
#print Ordinary.delta
#print Ordinary.Good
#print Ordinary.Tail
#check Ordinary.zero_power
#check Ordinary.first_power
#check Ordinary.squares
#check Ordinary.cubic_bad
#check Ordinary.cubes
#check Ordinary.high_powers
#check Ordinary.rows
#check Ordinary.tails
#check Ordinary.classification
#print axioms Ordinary.zero_power
#print axioms Ordinary.first_power
#print axioms Ordinary.squares
#print axioms Ordinary.cubic_bad
#print axioms Ordinary.cubes
#print axioms Ordinary.high_powers
#print axioms Ordinary.rows
#print axioms Ordinary.tails
#print axioms Ordinary.classification
