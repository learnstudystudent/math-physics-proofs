import OrdinarySum

/-! A square row has precisely one extra interior zero, at n=j=2. -/
namespace OrdinarySquare
open Finset Polynomial
open Franel (row)

theorem lower_pos {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j ≤ n)
    (he : ¬ (n = 2 ∧ j = 2)) :
    0 < (R (n-1)*R (n+1) - R n ^ 2).coeff j := by
  have hs := summed (n:=n) (j:=j) (a:=0) (b:=j+1) (by omega) (by omega) (by omega)
  have hp : 0 < ∑ k ∈ Ico 0 (j+1), part n j k := by
    apply sum_pos'
    · intro k hk
      rw [mem_Ico] at hk
      unfold part
      apply mul_nonneg (wt_pos (by omega) (by omega)).le
      have eq : (j:ℚ) = (k:ℚ) + (j-k:ℕ) := by exact_mod_cast (show j = k+(j-k) by omega)
      rcases lt_trichotomy (j-k) k with h | h | h
      · have t := right_pos (n:=n) h (by omega) (by omega)
        rw [eq]
        exact t.le
      · rw [h,sub_self,zero_div,center]
      · have t := right_pos (n:=n) h (by omega) (by omega)
        rw [eq,add_comm (k:ℚ),show ((k:ℚ)-(j-k:ℕ))/2 = -(((j-k:ℕ):ℚ)-k)/2 by ring,
          neg_div,rem_even]
        exact t.le
    · refine ⟨j,mem_Ico.mpr (by omega),?_⟩
      have t := right_pos (n:=n) (k:=j) (l:=0) hj (by omega) (by omega)
      unfold part
      apply mul_pos (wt_pos (by omega) (by omega))
      simpa using t
  rw [hs,show flux n j 0 = 0 by simp [flux],show flux n j (j+1) = 0 by simp [flux],
    sub_zero,add_zero,← low_coeff] at hp
  have ht := norm_pos hn hj
  rw [coeff_sub]
  exact pos_of_mul_pos_right hp (by positivity)

theorem inner_pos {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hj' : j < 2*n)
    (he : ¬ (n = 2 ∧ j = 2)) :
    0 < (R (n-1)*R (n+1) - R n ^ 2).coeff j := by
  by_cases hl : j ≤ n
  · exact lower_pos hn hj hl he
  rw [← reflected hn (by omega : j ≤ 2*n)]
  exact lower_pos hn (by omega) (by omega) (by omega)

theorem boundary {n j : ℕ} (hn : 0 < n) (hj : j = 0 ∨ 2*n ≤ j) :
    (R (n-1)*R (n+1) - R n ^ 2).coeff j = 0 := by
  have hc : (R (n-1)*R (n+1) - R n ^ 2).coeff 0 = 0 := by
    simp [pow_two,row_coeff,row]
  rcases hj with rfl | h
  · exact hc
  rcases h.eq_or_lt with rfl | hgt
  · simpa using reflected (by omega : 0<n) (show 0 ≤ 2*n by omega) |>.trans hc
  rw [pow_two,coeff_sub,outside (n-1) (n+1) j (by omega),outside n n j (by omega),sub_zero]

theorem exceptional : (R (2-1) * R (2+1) - R 2 ^ 2).coeff 2 = 0 := by
  rw [pow_two,coeff_sub,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,row_coeff]
  norm_num [row, Nat.choose]

theorem specification (n j : ℕ) (hn : 0 < n) :
    let t := (R (n-1)*R (n+1) - R n ^ 2).coeff j
    0 ≤ t ∧ (0 < t ↔ 0 < j ∧ j < 2*n ∧ ¬ (n = 2 ∧ j = 2)) ∧
      (t = 0 ↔ j = 0 ∨ 2*n ≤ j ∨ n = 2 ∧ j = 2) := by
  dsimp only
  by_cases h : 0 < j ∧ j < 2*n ∧ ¬ (n = 2 ∧ j = 2)
  · have hpos := inner_pos hn h.1 h.2.1 h.2.2
    exact ⟨hpos.le, iff_of_true hpos h, iff_of_false hpos.ne' (by omega)⟩
  · have hz : j = 0 ∨ 2*n ≤ j ∨ n = 2 ∧ j = 2 := by omega
    have ht : (R (n-1)*R (n+1) - R n ^ 2).coeff j = 0 := by
      rcases hz with h | h | ⟨rfl,rfl⟩
      · exact boundary hn (.inl h)
      · exact boundary hn (.inr h)
      · exact exceptional
    rw [ht]
    exact ⟨le_rfl, iff_of_false (lt_irrefl _) h, iff_of_true rfl hz⟩

/-- Ordinary binomial squares. -/
noncomputable def F (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Icc 0 n, monomial k ((Nat.choose n k : ℤ)^2)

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
theorem square (n j : ℕ) (hn : 0 < n) :
    let t := (F (n-1) * F (n+1) - F n ^ 2).coeff j
    0 ≤ t ∧ (0 < t ↔ 0 < j ∧ j < 2*n ∧ ¬ (n = 2 ∧ j = 2)) ∧
      (t = 0 ↔ j = 0 ∨ 2*n ≤ j ∨ n = 2 ∧ j = 2) := by
  have h := specification n j hn
  dsimp only at h ⊢
  rw [← diff_int] at h
  exact_mod_cast h

end OrdinarySquare

#check OrdinarySquare.square
#print axioms OrdinarySquare.square
