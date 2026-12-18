import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Strict coefficient positivity for the square of the rising-binomial array.
The polynomial correction has degree five in the shift variable.
-/
namespace SunSquare

def tri (h n : ℚ) : ℚ := (n+1)*(h+n)+n*(h+n+1)
def scale (h n : ℚ) := 216*h*n^3

def flow (h n y : ℚ) : ℚ :=
  tri h n*y*(216*n^3+h^2+24*h*(y^2-1)-4*(y^2-1)^2)

def symmTerm (h n d : ℚ) : ℚ :=
  let a := h+n
  n^2 * (((a+d)*(a+d+1))^2 + ((a-d)*(a-d+1))^2)
    - 2*(n+1)^2*((a+d)*(a-d))^2

def remTerm (h n d : ℚ) : ℚ :=
  let a := h+n
  scale h n * symmTerm h n d
    + ((a+d)*(h-d))^2 * flow h n (2*d+1)
    - ((a-d)*(h+d))^2 * flow h n (2*d-1)

def endTerm (h n : ℚ) : ℚ :=
  let a := n^2*(2*n*(2*n+1))^2 - 2*(n+1)^2*(4*n*h)^2
  let b := (2*n*h)^2 * flow h n (2*(n-h)-1)
  (2*h-1)^2 * (scale h n*a - b) + scale h n*n^4*(4*(2*n+1)*(2*h-n))^2

theorem flow_odd (h n y : ℚ) : flow h n (-y) = -flow h n y := by
  unfold flow
  simp only [neg_sq, mul_neg, neg_mul]

theorem rem_even (h n d : ℚ) : remTerm h n (-d) = remTerm h n d := by
  unfold remTerm symmTerm
  rw [show 2*(-d)+1 = -(2*d-1) by ring, show 2*(-d)-1 = -(2*d+1) by ring,
    flow_odd, flow_odd]
  ring

theorem scale_pos {h n : ℚ} (hh : 0 < h) (hn : 0 < n) : 0 < scale h n := by
  unfold scale
  positivity

theorem center_pos {h n : ℚ} (hh : 0 < h) (hn : 0 < n) :
    0 < remTerm h n 0 := by
  have he : remTerm h n 0 = 2*h^4*(h+n)^2*tri h n := by
    unfold remTerm symmTerm scale flow tri
    ring
  rw [he]
  unfold tri
  positivity

end SunSquare
