import RisingRows

/-! A transparent, kernel-computable test for the finite transition rows.
The recurrence computes the original convolution, without using a matrix of claims. -/
namespace Rising
open Polynomial Finset Sharpness

def term (m r k : ℕ) : ℕ :=
  if k ≤ r then ((r+k).factorial / (k.factorial*r.factorial))^m else 0

theorem term_eq (m r k : ℕ) : (term m r k : ℤ) = (R m r).coeff k := by
  unfold term
  rw [coeff,Nat.choose_eq_factorial_div_factorial (show k ≤ r+k by omega)]
  split <;> simp

def conv (m a b j : ℕ) : ℕ → ℕ
  | 0 => 0
  | u+1 => conv m a b j u + term m a u * term m b (j-u)

theorem conv_eq (m a b j u : ℕ) :
    (conv m a b j u : ℤ) =
      ∑ k ∈ range u, (R m a).coeff k * (R m b).coeff (j-k) := by
  induction u with
  | zero => simp [conv]
  | succ u ih => rw [conv,Nat.cast_add,Nat.cast_mul,term_eq,term_eq,ih,sum_range_succ]

theorem delta_conv (m n j : ℕ) :
    (delta m n).coeff j =
      (conv m (n-1) (n+1) j (j+1) : ℤ) - (conv m n n j (j+1) : ℤ) := by
  unfold delta
  rw [pow_two,coeff_sub,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,conv_eq,conv_eq]

def check (m n : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => check m n j && decide (conv m n n (j+1) (j+2) < conv m (n-1) (n+1) (j+1) (j+2))

theorem checked {m n r : ℕ} (h : check m n r = true) :
    ∀ j : ℕ, 1 ≤ j → j ≤ r → 0 < (delta m n).coeff j := by
  induction r with
  | zero => intro j hj hj'; omega
  | succ r ih =>
    intro j hj hj'
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases hj'.eq_or_lt with rfl | hlt
    · rw [delta_conv,sub_pos]
      exact_mod_cast h.2
    · exact ih h.1 j hj (by omega)

theorem test_strict (m n : ℕ) (h : check m n (2*n) = true) : Strict m n := checked h

set_option maxHeartbeats 0
set_option maxRecDepth 6000
/-- Smallest failing exponent among the high powers at each centre n ≥ 3. -/
def stop (n : ℕ) :=
  if n = 3 then 11 else if n = 4 then 7 else if n ≤ 6 then 6 else if n ≤ 22 then 5 else 4

theorem stop_cond (n : ℕ) :
    (n = 3 ∧ stop n = 11) ∨ (n = 4 ∧ stop n = 7) ∨
    (n ≠ 3 ∧ n ≠ 4 ∧ n ≤ 6 ∧ stop n = 6) ∨
    (7 ≤ n ∧ n ≤ 22 ∧ stop n = 5) ∨ (23 ≤ n ∧ stop n = 4) := by
  unfold stop
  split_ifs <;> omega

theorem test_4_3 : Strict 4 3 := test_strict 4 3 (by decide +kernel)
theorem test_5_3 : Strict 5 3 := test_strict 5 3 (by decide +kernel)
theorem test_6_3 : Strict 6 3 := test_strict 6 3 (by decide +kernel)
theorem test_7_3 : Strict 7 3 := test_strict 7 3 (by decide +kernel)
theorem test_8_3 : Strict 8 3 := test_strict 8 3 (by decide +kernel)
theorem test_9_3 : Strict 9 3 := test_strict 9 3 (by decide +kernel)
theorem test_10_3 : Strict 10 3 := test_strict 10 3 (by decide +kernel)
theorem test_4_4 : Strict 4 4 := test_strict 4 4 (by decide +kernel)
theorem test_5_4 : Strict 5 4 := test_strict 5 4 (by decide +kernel)
theorem test_6_4 : Strict 6 4 := test_strict 6 4 (by decide +kernel)
theorem test_4_5 : Strict 4 5 := test_strict 4 5 (by decide +kernel)
theorem test_5_5 : Strict 5 5 := test_strict 5 5 (by decide +kernel)
theorem test_4_6 : Strict 4 6 := test_strict 4 6 (by decide +kernel)
theorem test_5_6 : Strict 5 6 := test_strict 5 6 (by decide +kernel)
theorem test_4_7 : Strict 4 7 := test_strict 4 7 (by decide +kernel)
theorem test_4_8 : Strict 4 8 := test_strict 4 8 (by decide +kernel)
theorem test_4_9 : Strict 4 9 := test_strict 4 9 (by decide +kernel)
theorem test_4_10 : Strict 4 10 := test_strict 4 10 (by decide +kernel)
theorem test_4_11 : Strict 4 11 := test_strict 4 11 (by decide +kernel)
theorem test_4_12 : Strict 4 12 := test_strict 4 12 (by decide +kernel)
theorem test_4_13 : Strict 4 13 := test_strict 4 13 (by decide +kernel)
theorem test_4_14 : Strict 4 14 := test_strict 4 14 (by decide +kernel)
theorem test_4_15 : Strict 4 15 := test_strict 4 15 (by decide +kernel)
theorem test_4_16 : Strict 4 16 := test_strict 4 16 (by decide +kernel)
theorem test_4_17 : Strict 4 17 := test_strict 4 17 (by decide +kernel)
theorem test_4_18 : Strict 4 18 := test_strict 4 18 (by decide +kernel)
theorem test_4_19 : Strict 4 19 := test_strict 4 19 (by decide +kernel)
theorem test_4_20 : Strict 4 20 := test_strict 4 20 (by decide +kernel)
theorem test_4_21 : Strict 4 21 := test_strict 4 21 (by decide +kernel)
theorem test_4_22 : Strict 4 22 := test_strict 4 22 (by decide +kernel)

theorem window (m n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 22) (hm : 4 ≤ m)
    (hs : m < stop n) : Strict m n := by
  have h := stop_cond n
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact test_4_3
    · exact test_4_4
    · exact test_4_5
    · exact test_4_6
    · exact test_4_7
    · exact test_4_8
    · exact test_4_9
    · exact test_4_10
    · exact test_4_11
    · exact test_4_12
    · exact test_4_13
    · exact test_4_14
    · exact test_4_15
    · exact test_4_16
    · exact test_4_17
    · exact test_4_18
    · exact test_4_19
    · exact test_4_20
    · exact test_4_21
    · exact test_4_22
  · rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
      rfl | rfl | rfl | rfl
    · exact test_5_3
    · exact test_5_4
    · exact test_5_5
    · exact test_5_6
  · rcases (show n = 3 ∨ n = 4 by omega) with
      rfl | rfl
    · exact test_6_3
    · exact test_6_4
  · have hn' : n = 3 := by omega
    subst n
    exact test_7_3
  · have hn' : n = 3 := by omega
    subst n
    exact test_8_3
  · have hn' : n = 3 := by omega
    subst n
    exact test_9_3
  · have hn' : n = 3 := by omega
    subst n
    exact test_10_3

end Rising
