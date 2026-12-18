import FranelMain

/-! Integer polynomials and the precise starting index for the tail. -/
namespace Franel
open Finset Polynomial

/-- Ordinary cubic (Franel) polynomials. -/
noncomputable def F (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Icc 0 n, monomial k ((Nat.choose n k : ℤ)^3)

theorem row_int (n j : ℕ) : ((F n).coeff j : ℚ) = (R n).coeff j := by
  unfold F R
  rw [Nat.range_succ_eq_Icc_zero,finsetSum_coeff,finsetSum_coeff,Int.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [C_mul_X_pow_eq_monomial]
  by_cases h : k = j <;> simp [h,row]

theorem mul_int (a b j : ℕ) :
    ((F a * F b).coeff j : ℚ) = (R a * R b).coeff j := by
  rw [coeff_mul,coeff_mul,Int.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [Int.cast_mul,row_int,row_int]

theorem diff_int (n j : ℕ) :
    ((F (n-1)*F (n+1) - F n ^ 2).coeff j : ℚ) =
    (R (n-1)*R (n+1) - R n ^ 2).coeff j := by
  rw [pow_two,pow_two,coeff_sub,coeff_sub,Int.cast_sub,mul_int,mul_int]

/-- Full signs, including the constant coefficient and the upper endpoint. -/
theorem franel (n j : ℕ) (hn : 9 ≤ n) :
    let t := (F (n-1) * F (n+1) - F n ^ 2).coeff j
    0 ≤ t ∧ (0 < t ↔ 0 < j ∧ j < 2*n) ∧ (t = 0 ↔ j = 0 ∨ 2*n ≤ j) := by
  have h := specification n j hn
  dsimp only at h ⊢
  rw [← diff_int] at h
  exact_mod_cast h

/-- Four times the discriminating coefficient, over the integers. -/
theorem at_two (n : ℕ) (hn : 2 ≤ n) :
    4 * (F (n-1)*F (n+1) - F n ^ 2).coeff 2 =
      3*(n:ℤ)*((n:ℤ)-1)*((n:ℤ)^2-9*n+6) := by
  have h := two_formula hn
  rw [← diff_int] at h
  have he := (eq_div_iff (show (4:ℚ) ≠ 0 by norm_num)).mp h
  rw [mul_comm] at he
  exact_mod_cast he

theorem obstruction : (F 7 * F 9 - F 8 ^ 2).coeff 2 = -84 := by
  have h := at_two 8 (by decide)
  change 4 * (F 7 * F 9 - F 8 ^ 2).coeff 2 =
    3*(8:ℤ)*(8-1)*(8^2-9*8+6) at h
  linarith only [h]

/-- A tail starts at s, so the first three consecutive rows have centre s+1. -/
def Tail (s : ℕ) : Prop :=
  ∀ n j : ℕ, s < n → 0 ≤ (F (n-1) * F (n+1) - F n ^ 2).coeff j

theorem tail_iff (s : ℕ) : Tail s ↔ 8 ≤ s := by
  constructor
  · intro h
    by_contra bad
    have hh := h 8 2 (by omega)
    change 0 ≤ (F 7 * F 9 - F 8 ^ 2).coeff 2 at hh
    rw [obstruction] at hh
    norm_num at hh
  · intro hs n j hn
    exact (franel n j (by omega)).1

/-- Sun, Conjecture 1.1(i), first sentence, written with shifted indices. -/
theorem sun_first (r j : ℕ) :
    0 ≤ (F (r+8) * F (r+10) - F (r+9) ^ 2).coeff j := by
  exact (tail_iff 8).mpr le_rfl (r+9) j (by omega)

theorem threshold (s : ℕ) :
    (∀ r j : ℕ, s ≤ r → 0 ≤ (F r * F (r+2) - F (r+1) ^ 2).coeff j) ↔ 8 ≤ s := by
  rw [← tail_iff]
  constructor
  · intro h n j hn
    have h' := h (n-1) j (by omega)
    rwa [show n-1+2=n+1 by omega,show n-1+1=n by omega] at h'
  · intro h r j hr
    exact h (r+1) j (by omega)

end Franel

#print Franel.F
#print Franel.Tail
#check Franel.franel
#check Franel.at_two
#check Franel.obstruction
#check Franel.tail_iff
#check Franel.sun_first
#check Franel.threshold
#print axioms Franel.franel
#print axioms Franel.at_two
#print axioms Franel.obstruction
#print axioms Franel.tail_iff
#print axioms Franel.sun_first
#print axioms Franel.threshold
