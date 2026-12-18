import FranelBinom

/-! The lower half of each convolution, and its exact reflection. -/
namespace Franel
open Finset Polynomial

noncomputable def R (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n+1), C (row n k ^ 3) * X^k

theorem row_coeff (n j : ℕ) : (R n).coeff j = row n j ^ 3 := by
  unfold R
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j ≤ n
  · simp [h]
  · simp [h, row, Nat.choose_eq_zero_of_lt (show n < j by omega)]

theorem convolution (a b j : ℕ) :
    (R a * R b).coeff j =
      ∑ k ∈ Ico 0 (j + 1), (row a k * row b (j-k))^3 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.Ico_zero_eq_range]
  simp only [row_coeff, mul_pow]

theorem low_coeff (n j : ℕ) :
    (R (n-1) * R (n+1)).coeff j - (R n ^ 2).coeff j =
      ∑ k ∈ Ico 0 (j+1), (leftProd n k (j-k) - selfProd n k (j-k)) := by
  rw [pow_two,convolution,convolution, sum_sub_distrib]
  rfl

theorem valid_convolution (a b j : ℕ) :
    (R a * R b).coeff j =
      ∑ k ∈ Ico (j-b) (min a j + 1), (row a k * row b (j-k))^3 := by
  rw [convolution]
  symm
  apply sum_subset
  · intro k hk
    rw [mem_Ico] at *
    omega
  · intro k hk hnot
    rw [mem_Ico] at hk hnot
    rcases (show a < k ∨ b < j-k by omega) with h | h <;>
      simp [row,Nat.choose_eq_zero_of_lt h]

theorem reflect (a b j : ℕ) (hj : j ≤ a+b) :
    (R a * R b).coeff (a+b-j) = (R a * R b).coeff j := by
  rw [valid_convolution,valid_convolution]
  refine Finset.sum_bij' (fun k _ => a-k) (fun k _ => a-k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Ico] at hk ⊢
    omega
  · intro k hk
    rw [mem_Ico] at hk ⊢
    omega
  · intro k hk
    rw [mem_Ico] at hk
    omega
  · intro k hk
    rw [mem_Ico] at hk
    omega
  · intro k hk
    rw [mem_Ico] at hk
    have he : j-(a-k) = b-(a+b-j-k) := by omega
    unfold row
    rw [he, Nat.choose_symm (show k ≤ a by omega),
      Nat.choose_symm (show a+b-j-k ≤ b by omega)]

theorem outside (a b j : ℕ) (hj : a+b < j) : (R a * R b).coeff j = 0 := by
  rw [valid_convolution, Ico_eq_empty_of_le (by omega : min a j+1 ≤ j-b), sum_empty]

theorem reflected {n j : ℕ} (hn : 0 < n) (hj : j ≤ 2*n) :
    (R (n-1)*R (n+1) - R n ^ 2).coeff (2*n-j) =
      (R (n-1)*R (n+1) - R n ^ 2).coeff j := by
  have h₁ := reflect (n-1) (n+1) j (by omega)
  have h₂ := reflect n n j (by omega)
  rw [show n-1+(n+1)=2*n by omega] at h₁
  rw [show n+n=2*n by omega] at h₂
  rw [pow_two,coeff_sub,coeff_sub,h₁,h₂]

theorem summed {n j a b : ℕ} (hn : 0 < n) (hab : a ≤ b) (hs : a+b = j+1) :
    (∑ k ∈ Ico a b, part n j k) =
      2 * norm n j * (∑ k ∈ Ico a b, (leftProd n k (j-k) - selfProd n k (j-k))) +
      (flux n j b - flux n j a) := by
  have eqpoint : ∀ k ∈ Ico a b, part n j k =
      norm n j * (leftProd n k (j-k) + leftProd n (j-k) k - 2*selfProd n k (j-k)) +
      (flux n j (k+1) - flux n j k) := by
    intro k hk
    rw [mem_Ico] at hk
    have H := pair_eq hn k (j-k)
    rwa [show k+(j-k)=j by omega] at H
  have rev : (∑ k ∈ Ico a b, leftProd n (j-k) k) =
      ∑ k ∈ Ico a b, leftProd n k (j-k) := by
    have T := sum_Ico_reflect (fun k => leftProd n k (j-k)) a (show b ≤ j+1 by omega)
    rw [show j+1-b=a by omega,show j+1-a=b by omega] at T
    refine Eq.trans ?_ T
    apply sum_congr rfl
    intro k hk
    rw [mem_Ico] at hk
    rw [show j-(j-k)=k by omega]
  rw [sum_congr rfl eqpoint,sum_add_distrib,sum_Ico_sub _ hab,← mul_sum,
      sum_sub_distrib, sum_add_distrib, rev, ← mul_sum, sum_sub_distrib]
  ring

end Franel
