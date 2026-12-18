import FranelPos
import FranelSum

/-! The exceptional pair of degrees, positivity in the lower half and reflection. -/
namespace Franel
open Finset Polynomial

theorem row_zero (r : ℕ) : row r 0 = 1 := by simp [row]
theorem row_one (r : ℕ) : row r 1 = (r:ℚ) := by simp [row]

theorem row_two (r : ℕ) (h : 1 ≤ r) : row r 2 = (r:ℚ)*((r:ℚ)-1)/2 := by
  have he := Nat.choose_succ_right_eq r 1
  rw [Nat.choose_one_right] at he
  have q := congrArg (fun a : ℕ => (a:ℚ)) he
  simp only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at q
  unfold row
  linarith

theorem two_formula {n : ℕ} (hn : 2 ≤ n) :
    (R (n-1)*R (n+1) - R n ^ 2).coeff 2 =
      3*(n:ℚ)*((n:ℚ)-1)*((n:ℚ)^2-9*n+6)/4 := by
  rw [pow_two,coeff_sub,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,row_coeff]
  norm_num [row_two (n-1) (by omega),row_two n (by omega),row_two (n+1) (by omega),
    row_one, row_zero, Nat.cast_sub (by omega : 1≤n)]
  ring

theorem coeff_two_pos {n : ℕ} (hn : 9 ≤ n) :
    0 < (R (n-1)*R (n+1) - R n ^ 2).coeff 2 := by
  rw [two_formula (by omega)]
  have hv : 9 ≤ (n:ℚ) := by exact_mod_cast hn
  have hp : 0 < (n:ℚ)^2-9*n+6 := by nlinarith
  have hw : 0 < (n:ℚ)-1 := by linarith
  positivity

theorem lower_pos {n j : ℕ} (hn : 9 ≤ n) (hj : 0 < j) (hjn : j ≤ n) :
    0 < (R (n-1)*R (n+1) - R n ^ 2).coeff j := by
  by_cases he : j = 2
  · subst j
    exact coeff_two_pos hn
  have hs := summed (n:=n) (j:=j) (a:=0) (b:=j+1) (by omega) (by omega) (by omega)
  have hp : 0 < ∑ k ∈ Ico 0 (j+1), part n j k := by
    apply sum_pos
    · intro k hk
      rw [mem_Ico] at hk
      have e := inside_pos (k:=k) (l:=j-k) hn (by omega) (by omega) (by omega)
      rw [← Nat.cast_add,show k+(j-k)=j by omega] at e
      exact mul_pos (wt_pos (by omega) (by omega)) e
    · exact ⟨0, mem_Ico.mpr (by omega)⟩
  rw [hs, show flux n j 0 = 0 by simp [flux],show flux n j (j+1) = 0 by simp [flux],
    sub_zero,add_zero,← low_coeff] at hp
  have ht := norm_pos (by omega : 0<n) hj hjn
  rw [coeff_sub]
  exact pos_of_mul_pos_right hp (by positivity)

theorem inner_pos {n j : ℕ} (hn : 9 ≤ n) (hj : 0 < j) (hj' : j < 2*n) :
    0 < (R (n-1)*R (n+1) - R n ^ 2).coeff j := by
  by_cases hl : j ≤ n
  · exact lower_pos hn hj hl
  rw [← reflected (by omega : 0<n) (by omega : j ≤ 2*n)]
  exact lower_pos hn (by omega) (by omega)

theorem boundary {n j : ℕ} (hn : 9 ≤ n) (hj : j = 0 ∨ 2*n ≤ j) :
    (R (n-1)*R (n+1) - R n ^ 2).coeff j = 0 := by
  have hc : (R (n-1)*R (n+1) - R n ^ 2).coeff 0 = 0 := by
    simp [pow_two,row_coeff,row_zero]
  rcases hj with rfl | h
  · exact hc
  rcases h.eq_or_lt with rfl | hgt
  · simpa using reflected (by omega : 0<n) (show 0 ≤ 2*n by omega) |>.trans hc
  rw [pow_two,coeff_sub,outside (n-1) (n+1) j (by omega),outside n n j (by omega),sub_zero]

theorem specification (n j : ℕ) (hn : 9 ≤ n) :
    let t := (R (n-1)*R (n+1) - R n ^ 2).coeff j
    0 ≤ t ∧ (0 < t ↔ 0 < j ∧ j < 2*n) ∧ (t = 0 ↔ j = 0 ∨ 2*n ≤ j) := by
  dsimp only
  by_cases h : 0 < j ∧ j < 2*n
  · have hpos := inner_pos hn h.1 h.2
    exact ⟨hpos.le, iff_of_true hpos h, iff_of_false hpos.ne' (by omega)⟩
  · have hz : j = 0 ∨ 2*n ≤ j := by omega
    rw [boundary hn hz]
    simp [hz,h]

end Franel
