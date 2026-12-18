import Classification

/-! Low powers, with a proof that the truncated rows fail at every centre. -/
namespace Rising
open Polynomial Finset Sharpness

noncomputable def delta (m n : ℕ) := R m (n-1) * R m (n+1) - R m n ^ 2

def Good (m n : ℕ) : Prop := ∀ j : ℕ, 0 ≤ (delta m n).coeff j
def Strict (m n : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2*n → 0 < (delta m n).coeff j

theorem coeff (m n j : ℕ) :
    (R m n).coeff j = if j ≤ n then (((n+j).choose j : ℤ)^m) else 0 := by
  unfold R
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp

theorem outside (m a b j : ℕ) (h : a+b < j) : (R m a * R m b).coeff j = 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_eq_zero
  intro k _
  rcases (show a < k ∨ b < j-k by omega) with hh | hh <;> simp [coeff,hh.not_ge]

theorem zero_boundary (m n j : ℕ) (hn : 0 < n) (h : j = 0 ∨ 2*n < j) :
    (delta m n).coeff j = 0 := by
  unfold delta
  rw [pow_two,coeff_sub]
  rcases h with rfl | hj
  · simp [coeff]
  rw [outside m (n-1) (n+1) j (by omega),outside m n n j (by omega),sub_zero]

theorem good_of_strict {m n : ℕ} (hn : 0 < n) (hs : Strict m n) : Good m n := by
  intro j
  by_cases h : j = 0 ∨ 2*n < j
  · rw [zero_boundary m n j hn h]
  exact (hs j (by omega) (by omega)).le

theorem zero_power (n : ℕ) (hn : 0 < n) : (delta 0 n).coeff n = -1 := by
  unfold delta
  rw [pow_two,coeff_sub,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← sum_sub_distrib,Finset.sum_range_succ]
  have h : ∀ k ∈ range n,
      (R 0 (n-1)).coeff k * (R 0 (n+1)).coeff (n-k) -
        (R 0 n).coeff k * (R 0 n).coeff (n-k) = 0 := by
    intro k hk
    rw [mem_range] at hk
    simp [coeff,show k ≤ n-1 by omega,show k ≤ n by omega,show n-k ≤ n+1 by omega]
  rw [sum_eq_zero h]
  simp [coeff,show ¬ n ≤ n-1 by omega]

noncomputable def fringe (n : ℕ) := (1-X)*R 1 n - R 1 (n-1)

theorem first_diff (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (fringe n).coeff k = if k=n then ((n-1+n).choose n : ℤ) else 0 := by
  unfold fringe
  rw [sub_mul,one_mul,coeff_sub,coeff_sub]
  cases k with
  | zero => simp [coeff,hn.ne]
  | succ k =>
    rw [coeff_X_mul,coefficient 1 n _ hk, coefficient 1 n k (by omega),coeff 1 (n-1)]
    have h : (n+k.succ).choose k.succ =
        (n+k).choose k + (n-1+k.succ).choose k.succ := by
      rw [show n-1+k.succ=n+k by omega]
      exact Nat.choose_succ_succ (n+k) k
    rw [h]
    by_cases he : k.succ = n
    · simp only [ite_eq_right (show ¬ k.succ ≤ n-1 by omega),ite_eq_left he,pow_one,
          Nat.cast_add,add_sub_cancel_left,sub_zero]
      rw [he]
    simp [he,show k.succ ≤ n-1 by omega]

theorem fringe_prod (n b j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    (fringe n * R 1 b).coeff j = if j=n then ((n-1+n).choose n : ℤ) else 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
  have h (k : ℕ) (h : k ∈ range j) : (fringe n).coeff k * (R 1 b).coeff (j-k) = 0 := by
    rw [mem_range] at h
    rw [first_diff n k hn (by omega),ite_eq_right (by omega),zero_mul]
  rw [sum_eq_zero h,zero_add,first_diff n j hn hj]
  simp [coeff]

theorem first_power (n : ℕ) (hn : 0 < n) :
    (delta 1 n).coeff n = -((n-1+n).choose n : ℤ) := by
  have h : delta 1 n = fringe (n+1)*R 1 n - fringe n * R 1 (n+1) := by
    unfold delta fringe
    rw [Nat.add_sub_cancel]
    ring
  rw [h,coeff_sub,fringe_prod (n+1) n n (by omega) (by omega),
      fringe_prod n (n+1) n hn le_rfl,ite_eq_right (by omega),ite_eq_left rfl,zero_sub]

theorem not_low (m n : ℕ) (hn : 0 < n) (hm : m ≤ 1) : ¬ Good m n := by
  intro h
  have ht := h n
  rcases (show m=0 ∨ m=1 by omega) with rfl | rfl
  · rw [zero_power n hn] at ht
    norm_num at ht
  rw [first_power n hn] at ht
  have hp := Nat.choose_pos (show n ≤ n-1+n by omega)
  omega

end Rising
