import FranelCore

/-! The ordinary array uses the next row as a common weight. The degree n
term of row n-1 is zero, so the whole lower half uses one interval. -/
namespace Franel
open Finset Polynomial

def row (n k : ℕ) : ℚ := Nat.choose n k
def base (n k : ℕ) : ℚ := row (n+1) k
def wt (n k l : ℕ) := (base n k * base n l)^3
def leftProd (n k l : ℕ) := (row (n-1) k * row (n+1) l)^3
def selfProd (n k l : ℕ) := (row n k * row n l)^3
def norm (n j : ℕ) : ℚ :=
  ((n:ℚ)+1)^6*n^3 * scale ((j:ℚ)/2) (n+1)

def flux (n j k : ℕ) : ℚ :=
  if k ≤ j then
    wt n k (j-k) * ((((n:ℚ)+1) - (j-k:ℕ)) * k)^3 *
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
  exact pow_pos (mul_pos (hb k hk) (hb l hl)) 3

theorem norm_pos {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j ≤ n) :
    0 < norm n j := by
  have hl : (j:ℚ) ≤ n := by exact_mod_cast hjn
  have hp : 0 < (n:ℚ)+1-j/2 := by linarith
  unfold norm scale
  positivity

theorem base_n (n k : ℕ) :
    row n k * ((n:ℚ)+1) = base n k * ((n:ℚ)+1-k) := by
  have he := Nat.choose_mul_succ_eq n k
  by_cases hk : k ≤ n+1
  · have eg := congrArg (fun a : ℕ => (a:ℚ)) he
    simp only [Nat.cast_mul, Nat.cast_sub hk,Nat.cast_add,Nat.cast_one] at eg
    exact eg
  · simp [base,row,Nat.choose_eq_zero_of_lt (show n+1 < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega)]

theorem base_nn {n : ℕ} (hn : 0 < n) (k : ℕ) :
    row (n-1) k * ((n:ℚ)*((n:ℚ)+1)) =
      base n k * (((n:ℚ)+1-k)*((n:ℚ)-k)) := by
  have he := base_n (n-1) k
  unfold base at he
  rw [show n-1+1=n by omega, Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at he
  linear_combination ((n:ℚ)+1) * he + ((n:ℚ)-k) * base_n n k

theorem base_k (n k : ℕ) :
    base n (k+1) * ((k:ℚ)+1) = base n k * ((n:ℚ)+1-k) := by
  have he := Nat.choose_succ_right_eq (n+1) k
  by_cases hk : k ≤ n+1
  · have eg := congrArg (fun a : ℕ => (a:ℚ)) he
    simp only [Nat.cast_mul, Nat.cast_sub hk,Nat.cast_add,Nat.cast_one] at eg
    exact eg
  · simp [base,row,Nat.choose_eq_zero_of_lt (show n+1 < k by omega),
      Nat.choose_eq_zero_of_lt (show n+1 < k+1 by omega)]

theorem prod_left {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    ((n:ℚ)+1)^6*n^3 * leftProd n k l =
      wt n k l * ((n:ℚ)+1)^3 * (((n:ℚ)+1-k)*((n:ℚ)-k))^3 := by
  unfold leftProd wt
  calc
    _ = ((n:ℚ)+1)^3 * ((row (n-1) k * ((n:ℚ)*((n:ℚ)+1))) * base n l)^3 := by
      unfold base
      ring
    _ = _ := by rw [base_nn hn k]; ring

theorem prod_self (n k l : ℕ) :
    ((n:ℚ)+1)^6*n^3 * selfProd n k l =
      wt n k l * (n:ℚ)^3 * (((n:ℚ)+1-k)*((n:ℚ)+1-l))^3 := by
  unfold selfProd wt
  calc
    _ = (n:ℚ)^3 * ((row n k * ((n:ℚ)+1)) * (row n l * ((n:ℚ)+1)))^3 := by ring
    _ = _ := by rw [base_n n k, base_n n l]; ring

theorem prod_pair {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    ((n:ℚ)+1)^6*n^3 * (leftProd n k l + leftProd n l k - 2*selfProd n k l) =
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
    wt n (k+1) l * (((n:ℚ)+1-l)*((k:ℚ)+1))^3 =
    wt n k (l+1) * (((n:ℚ)+1-k)*((l:ℚ)+1))^3 := by
  unfold wt
  rw [← mul_pow, ← mul_pow]
  congr 1
  linear_combination base n l * ((n:ℚ)+1-l) * base_k n k -
    base n k * ((n:ℚ)+1-k) * base_k n l

theorem next_flux (n k l : ℕ) :
    flux n (k+l) (k+1) = wt n k l * (((n:ℚ)+1-k)*l)^3 *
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

end Franel
