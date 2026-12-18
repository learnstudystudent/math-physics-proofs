import RisingRows

/-! Centres one and two are uniformly strict, even for arbitrarily high powers. -/
namespace Rising
open Polynomial Finset Sharpness

theorem twice {a b : ℤ} (ha : 0 < a) (hab : a < b)
    (r : ℕ) (h : 2*a^r < b^r) (m : ℕ) (hm : r ≤ m) : 2*a^m < b^m := by
  induction m,hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [pow_succ,pow_succ,← mul_assoc]
    exact (mul_lt_mul_of_pos_right ih ha).trans (mul_lt_mul_of_pos_left hab
      (pow_pos (ha.trans hab) m))

theorem convex (m : ℕ) (hm : 2 ≤ m) : 2*(3:ℤ)^m < 2^m+4^m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m h ih =>
    have t := pow_lt_pow_left₀ (by decide : (2:ℤ) < 4) (by decide : (0:ℤ) ≤ 2)
      (show m ≠ 0 by omega)
    simp only [pow_succ]
    linarith

theorem small_one (m : ℕ) (hm : 4 ≤ m) : Strict m 1 := by
  intro j hj hj'
  have h := twice (a:=2) (b:=3) (by decide) (by decide) 2 (by decide) m (by omega)
  have t := pow_lt_pow_left₀ (by decide : (4:ℤ) < 6) (by decide : (0:ℤ) ≤ 4)
    (show m ≠ 0 by omega)
  rcases (show j=1 ∨ j=2 by omega) with rfl | rfl <;>
    unfold delta <;>
    rw [pow_two,coeff_sub,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    norm_num [Finset.sum_range_succ,coeff,Nat.choose] <;>
    try simp only [← mul_pow]
  all_goals
    norm_num
    linarith

theorem small_two (m : ℕ) (hm : 4 ≤ m) : Strict m 2 := by
  intro j hj hj'
  have h := twice (a:=6) (b:=8) (by decide) (by decide) 3 (by decide) m (by omega)
  have h1 := convex m (by omega)
  have h2 := pow_lt_pow_left₀ (by decide : (9:ℤ) < 10) (by decide : (0:ℤ) ≤ 9)
    (show m ≠ 0 by omega)
  have h3 := pow_lt_pow_left₀ (by decide : (18:ℤ) < 20) (by decide : (0:ℤ) ≤ 18)
    (show m ≠ 0 by omega)
  have h4 := pow_lt_pow_left₀ (by decide : (36:ℤ) < 40) (by decide : (0:ℤ) ≤ 36)
    (show m ≠ 0 by omega)
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl | rfl | rfl | rfl <;>
    unfold delta <;>
    rw [pow_two,coeff_sub,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    norm_num [Finset.sum_range_succ,coeff,Nat.choose] <;>
    try simp only [← mul_pow]
  all_goals
    norm_num
    linarith

end Rising
