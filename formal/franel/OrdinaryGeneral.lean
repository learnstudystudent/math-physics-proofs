import OrdinaryHigh
import OrdinarySquare

/-! Ordinary powers, including both low exponents, as integer polynomials. -/
namespace Ordinary
open Finset Polynomial

noncomputable def F (m n : ℕ) : ℤ[X] :=
  ∑ k ∈ Icc 0 n, monomial k ((Nat.choose n k : ℤ)^m)

noncomputable def delta (m n : ℕ) := F m (n-1)*F m (n+1) - F m n ^ 2

def Tail (m s : ℕ) : Prop := ∀ n j : ℕ, s < n → 0 ≤ (delta m n).coeff j

theorem coeff (m n j : ℕ) :
    (F m n).coeff j = if j ≤ n then ((n.choose j : ℤ)^m) else 0 := by
  unfold F
  rw [← Nat.range_succ_eq_Icc_zero,finsetSum_coeff]
  simp only [← C_mul_X_pow_eq_monomial,coeff_C_mul_X_pow]
  simp

theorem coeff_pos_power {m : ℕ} (hm : 0 < m) (n j : ℕ) :
    (F m n).coeff j = ((n.choose j : ℤ)^m) := by
  rw [coeff]
  split
  · rfl
  · rename_i h
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega),zero_pow hm.ne']

theorem zero_power (n : ℕ) (hn : 0 < n) : (delta 0 n).coeff n = -1 := by
  unfold delta
  rw [pow_two,coeff_sub,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← sum_sub_distrib,Finset.sum_range_succ]
  have h : ∀ k ∈ range n,
      (F 0 (n-1)).coeff k * (F 0 (n+1)).coeff (n-k) -
        (F 0 n).coeff k * (F 0 n).coeff (n-k) = 0 := by
    intro k hk
    rw [mem_range] at hk
    simp [coeff,show k ≤ n-1 by omega,show k ≤ n by omega,show n-k ≤ n+1 by omega]
  rw [sum_eq_zero h]
  simp [coeff,show ¬ n ≤ n-1 by omega]

theorem first_eq (n : ℕ) : F 1 n = ((X:ℤ[X])+1)^n := by
  unfold F
  rw [add_pow, Nat.range_succ_eq_Icc_zero]
  apply sum_congr rfl
  intro k _
  rw [← C_mul_X_pow_eq_monomial,pow_one,C_eq_natCast,one_pow,mul_one,mul_comm]

theorem first_power (n : ℕ) (hn : 0 < n) : delta 1 n = 0 := by
  unfold delta
  rw [first_eq,first_eq,first_eq,← pow_add,← pow_mul,show n-1+(n+1)=n*2 by omega,sub_self]

theorem coeff_two {m : ℕ} (hm : 0 < m) (n : ℕ) (hn : 2 ≤ n) :
    ((delta m n).coeff 2 : ℚ) =
      ((n:ℚ)*((n:ℚ)+1)/2)^m + (((n:ℚ)-1)*((n:ℚ)-2)/2)^m
       -2*((n:ℚ)*((n:ℚ)-1)/2)^m + ((n:ℚ)^2-1)^m - ((n:ℚ)^2)^m := by
  unfold delta
  rw [pow_two,coeff_sub,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,coeff_pos_power hm]
  push_cast
  have hc (k : ℕ) (hk : 1 ≤ k) : (k.choose 2 : ℚ) = (k:ℚ)*((k:ℚ)-1)/2 :=
    Franel.row_two k hk
  norm_num [hc (n-1) (by omega),hc n (by omega),hc (n+1) (by omega),
    Nat.cast_sub (by omega : 1 ≤ n)]
  rw [← mul_pow,← mul_pow,show ((n:ℚ)-1)*(n+1)=(n:ℚ)^2-1 by ring,
    show (n:ℚ)*n = (n:ℚ)^2 by ring,
    show (n:ℚ)-1-1=(n:ℚ)-2 by ring]
  ring

theorem high_powers (m n : ℕ) (hm : 4 ≤ m) (hn : 2 ≤ n) :
    (delta m n).coeff 2 < 0 := by
  have hq : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have h := OrdinaryHigh.obstruction hq m hm
  have he : (2:ℚ)^m * ((delta m n).coeff 2 : ℚ) = OrdinaryHigh.D n m := by
    rw [coeff_two (by omega) n hn]
    unfold OrdinaryHigh.D OrdinaryHigh.A OrdinaryHigh.B OrdinaryHigh.C OrdinaryHigh.U OrdinaryHigh.V
    rw [mul_sub,mul_add,mul_sub,mul_add,mul_left_comm _ (2:ℚ)]
    simp only [← mul_pow,mul_div_cancel₀ _ (show (2:ℚ) ≠ 0 by norm_num)]
  rw [← he] at h
  have ht := neg_of_mul_neg_right h (by positivity : 0 ≤ (2:ℚ)^m)
  exact_mod_cast ht

end Ordinary
