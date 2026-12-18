import OrdinaryKernel

/-! The ordinary array uses the next row as a common weight. The degree n
term of row n-1 is zero, so the whole lower half uses one interval. -/
namespace OrdinarySquare
open Finset Polynomial

open Franel (row base base_n base_nn base_k)

def wt (n k l : ℕ) := (base n k * base n l)^2
def leftProd (n k l : ℕ) := (row (n-1) k * row (n+1) l)^2
def selfProd (n k l : ℕ) := (row n k * row n l)^2
def norm (n j : ℕ) : ℚ :=
  ((n:ℚ)+1)^4*n^2 * scale ((j:ℚ)/2) (n+1)

def flux (n j k : ℕ) : ℚ :=
  if k ≤ j then
    wt n k (j-k) * ((((n:ℚ)+1) - (j-k:ℕ)) * k)^2 *
      flow ((j:ℚ)/2) (n+1) ((k:ℚ) - (j-k:ℕ) - 1)
  else 0

def part (n j k : ℕ) : ℚ :=
  wt n k (j-k) * remTerm ((j:ℚ)/2) (n+1) (((k:ℚ)-(j-k:ℕ))/2)

theorem wt_symm (n k l : ℕ) : wt n k l = wt n l k := by
  unfold wt
  rw [mul_comm]

theorem wt_pos {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) : 0 < wt n k l := by
  have hb (r : ℕ) (hr : r ≤ n) : 0 < base n r := by
    unfold base row
    exact_mod_cast Nat.choose_pos (show r ≤ n+1 by omega)
  exact pow_pos (mul_pos (hb k hk) (hb l hl)) 2

theorem norm_pos {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    0 < norm n j := by
  have ht : 0 < (n:ℚ)+1 := by positivity
  unfold norm scale
  positivity

theorem prod_left {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    ((n:ℚ)+1)^4*n^2 * leftProd n k l =
      wt n k l * ((n:ℚ)+1)^2 * (((n:ℚ)+1-k)*((n:ℚ)-k))^2 := by
  unfold leftProd wt
  calc
    _ = ((n:ℚ)+1)^2 * ((row (n-1) k * ((n:ℚ)*((n:ℚ)+1))) * base n l)^2 := by
      unfold base
      ring
    _ = _ := by rw [base_nn hn k]; ring

theorem prod_self (n k l : ℕ) :
    ((n:ℚ)+1)^4*n^2 * selfProd n k l =
      wt n k l * (n:ℚ)^2 * (((n:ℚ)+1-k)*((n:ℚ)+1-l))^2 := by
  unfold selfProd wt
  calc
    _ = (n:ℚ)^2 * ((row n k * ((n:ℚ)+1)) * (row n l * ((n:ℚ)+1)))^2 := by ring
    _ = _ := by rw [base_n n k, base_n n l]; ring

theorem prod_pair {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    ((n:ℚ)+1)^4*n^2 * (leftProd n k l + leftProd n l k - 2*selfProd n k l) =
    wt n k l * symmTerm (((k:ℚ)+l)/2) (n+1) (((k:ℚ)-l)/2) := by
  rw [mul_sub, mul_add, mul_left_comm _ (2:ℚ), prod_left hn, prod_left hn, prod_self,
      wt_symm n l k]
  unfold symmTerm
  dsimp only
  rw [show (n:ℚ)+1-((k:ℚ)+l)/2+(((k:ℚ)-l)/2) = (n:ℚ)+1-l by ring,
      show (n:ℚ)+1-((k:ℚ)+l)/2-(((k:ℚ)-l)/2) = (n:ℚ)+1-k by ring,
      show (n:ℚ)+1-l-1 = (n:ℚ)-l by ring,
      show (n:ℚ)+1-k-1 = (n:ℚ)-k by ring,add_sub_cancel_right]
  ring

theorem transfer (n k l : ℕ) :
    wt n (k+1) l * (((n:ℚ)+1-l)*((k:ℚ)+1))^2 =
    wt n k (l+1) * (((n:ℚ)+1-k)*((l:ℚ)+1))^2 := by
  unfold wt
  rw [← mul_pow, ← mul_pow]
  congr 1
  linear_combination base n l * ((n:ℚ)+1-l) * base_k n k -
    base n k * ((n:ℚ)+1-k) * base_k n l

theorem next_flux (n k l : ℕ) :
    flux n (k+l) (k+1) = wt n k l * (((n:ℚ)+1-k)*l)^2 *
      flow (((k:ℚ)+l)/2) (n+1) ((k:ℚ)-l+1) := by
  cases l with
  | zero => simp [flux]
  | succ l =>
    unfold flux
    rw [ite_eq_left (by omega), show k+l.succ-(k+1) = l by omega]
    push_cast
    rw [transfer]
    rw [show (k:ℚ)+1-l-1 = (k:ℚ)-(l+1)+1 by ring]

theorem pair_eq {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    part n (k+l) k =
    norm n (k+l) * (leftProd n k l + leftProd n l k - 2*selfProd n k l)
      + (flux n (k+l) (k+1) - flux n (k+l) k) := by
  rw [next_flux]
  unfold part norm flux
  rw [ite_eq_left (by omega), show k+l-k = l by omega, Nat.cast_add]
  unfold remTerm
  dsimp only
  rw [show (n:ℚ)+1-((k:ℚ)+l)/2+(((k:ℚ)-l)/2) = (n:ℚ)+1-l by ring,
      show (n:ℚ)+1-((k:ℚ)+l)/2-(((k:ℚ)-l)/2) = (n:ℚ)+1-k by ring,
      show ((k:ℚ)+l)/2-(((k:ℚ)-l)/2) = (l:ℚ) by ring,
      show ((k:ℚ)+l)/2+(((k:ℚ)-l)/2) = (k:ℚ) by ring,
      show 2*(((k:ℚ)-l)/2) = (k:ℚ)-l by ring]
  linear_combination -scale (((k:ℚ)+l)/2) (n+1) * prod_pair hn k l

noncomputable def R (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n+1), C (row n k ^ 2) * X^k

theorem row_coeff (n j : ℕ) : (R n).coeff j = row n j ^ 2 := by
  unfold R
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j ≤ n
  · simp [h]
  · simp [h, row, Nat.choose_eq_zero_of_lt (show n < j by omega)]

theorem convolution (a b j : ℕ) :
    (R a * R b).coeff j =
      ∑ k ∈ Ico 0 (j + 1), (row a k * row b (j-k))^2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.Ico_zero_eq_range]
  simp only [row_coeff, mul_pow]

theorem low_coeff (n j : ℕ) :
    (R (n-1) * R (n+1)).coeff j - (R n ^ 2).coeff j =
      ∑ k ∈ Ico 0 (j+1), (leftProd n k (j-k) - selfProd n k (j-k)) := by
  rw [pow_two,convolution,convolution, sum_sub_distrib]
  rfl

theorem valid_convolution (a b j : ℕ) :
    (R a * R b).coeff j =
      ∑ k ∈ Ico (j-b) (min a j + 1), (row a k * row b (j-k))^2 := by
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

end OrdinarySquare
