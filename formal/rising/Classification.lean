import SquareInteger
import Results

/-! Classification for every natural exponent, including the two small obstructions. -/
namespace Paper
open Finset Polynomial

/-- An independent row, with the complementary lower index and closed interval. -/
noncomputable def rising (m r : ℕ) : ℤ[X] :=
  ∑ k ∈ Icc 0 r, monomial k ((Nat.choose (r+k) r : ℤ)^m)

theorem rising_eq (m r : ℕ) : rising m r = Sharpness.R m r := by
  unfold rising Sharpness.R
  rw [Nat.range_succ_eq_Icc_zero]
  apply sum_congr rfl
  intro k _
  rw [Nat.choose_symm_add, C_mul_X_pow_eq_monomial]

theorem square_good : Good 2 := by
  intro n j hn
  exact SunSquare.sun_square n j hn

/-- The two smallest exponents already fail at n=j=1. -/
theorem first_coeff (m : ℕ) :
    (Sharpness.R m 0 * Sharpness.R m 2 - Sharpness.R m 1 ^ 2).coeff 1 =
      (3:ℤ)^m - 2*2^m := by
  rw [pow_two, coeff_sub, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : (Sharpness.R m 0).coeff 1 = 0 := by
    unfold Sharpness.R
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    simp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [h, Sharpness.coefficient m 0 0 (by decide),
    Sharpness.coefficient m 1 0 (by decide), Sharpness.coefficient m 1 1 (by decide),
    Sharpness.coefficient m 2 0 (by decide), Sharpness.coefficient m 2 1 (by decide),
    Nat.choose_one_right]
  ring

theorem complete (m : ℕ) : Good m ↔ m = 2 ∨ m = 3 := by
  constructor
  · intro h
    have hl : 2 ≤ m := by
      have he := h 1 1 (by decide)
      change 0 ≤ (Sharpness.R m 0 * Sharpness.R m 2 - Sharpness.R m 1 ^ 2).coeff 1 at he
      rw [first_coeff] at he
      by_contra hh
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> norm_num at he
    have hu : m ≤ 3 :=
      greatest.2 (show m ∈ {r : ℕ | 2 ≤ r ∧ Good r} from ⟨hl, h⟩)
    omega
  · rintro (rfl | rfl)
    · exact square_good
    · exact greatest.1.2

/-- Coefficientwise log-convexity of the explicit family, with all powers classified. -/
theorem classification (m : ℕ) :
    (∀ n j : ℕ, 0 < n →
      0 ≤ (rising m (n-1) * rising m (n+1) - rising m n ^ 2).coeff j)
      ↔ m = 2 ∨ m = 3 := by
  simp only [rising_eq]
  exact complete m

theorem strict_support (m n j : ℕ) (hm : m = 2 ∨ m = 3) (hn : 0 < n) :
    let t := (rising m (n-1) * rising m (n+1) - rising m n ^ 2).coeff j
    0 ≤ t ∧ (0 < t ↔ 1 ≤ j ∧ j ≤ 2*n) ∧ (t = 0 ↔ j = 0 ∨ 2*n < j) := by
  simp only [rising_eq]
  rcases hm with rfl | rfl
  · exact ⟨SunSquare.sun_square n j hn, SunSquare.sun_square_strict n j hn,
      SunSquare.sun_square_zero n j hn⟩
  · rw [cubic_row, cubic_row, cubic_row, row_agrees, row_agrees, row_agrees]
    exact ⟨SunCubic.sun_cubic n j hn, SunCubic.sun_cubic_strict n j hn,
      SunCubic.sun_cubic_zero n j hn⟩

/-- A uniform negative coefficient above the two admissible powers. -/
theorem failure (m n : ℕ) (hm : 4 ≤ m) (hn : 23 ≤ n) :
    (rising m (n-1) * rising m (n+1) - rising m n ^ 2).coeff 2 < 0 := by
  simp only [rising_eq]
  exact Sharpness.above_cubic m n hm hn

end Paper

#print Paper.rising
#check Paper.classification
#check Paper.strict_support
#check Paper.failure
#print axioms Paper.first_coeff
#print axioms Paper.complete
#print axioms Paper.classification
#print axioms Paper.strict_support
#print axioms Paper.failure
