import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A correction for the ordinary cubic binomial family.
Here p is n+1, h is half the target degree, and d is half the index difference. -/
namespace Franel

def tri (h p : ℚ) : ℚ :=
  let a := p-h
  let u := (p-1)*a
  let v := p*(a-1)
  u^2 + u*v + v^2

def scale (h p : ℚ) := 24*h^4*p^2*(p-h)^2

def flow (h p y : ℚ) : ℚ :=
  let a := p-h
  let J := 3*h^3+7*h^2*p-3*h*p^2-5*p^3
  tri h p*y*(24*h^2*p^2*a^2 + 2*h*a^4 + p*J*(y^2-1))

def symmTerm (h p d : ℚ) : ℚ :=
  let a := p-h
  p^3 * (((a+d)*(a+d-1))^3 + ((a-d)*(a-d-1))^3)
    - 2*(p-1)^3*((a+d)*(a-d))^3

def remTerm (h p d : ℚ) : ℚ :=
  let a := p-h
  scale h p * symmTerm h p d
    + ((a-d)*(h-d))^3 * flow h p (2*d+1)
    - ((a+d)*(h+d))^3 * flow h p (2*d-1)

theorem flow_odd (h p y : ℚ) : flow h p (-y) = -flow h p y := by
  unfold flow
  simp only [neg_sq, mul_neg, neg_mul]

theorem rem_even (h p d : ℚ) : remTerm h p (-d) = remTerm h p d := by
  unfold remTerm symmTerm
  rw [show 2*(-d)+1 = -(2*d-1) by ring, show 2*(-d)-1 = -(2*d+1) by ring,
    flow_odd, flow_odd]
  ring

theorem center_pos {h p : ℚ} (hh : 0 < h) (hp : 1 < p-h) :
    0 < remTerm h p 0 := by
  have he : remTerm h p 0 = 4*h^4*(p-h)^7*tri h p := by
    unfold remTerm symmTerm scale flow tri
    ring
  have ha : 0 < p-h := by linarith
  have hb : 0 < p-h-1 := by linarith
  have hc : 0 < p-1 := by linarith
  have hd : 0 < p := by linarith
  rw [he]
  unfold tri
  dsimp only
  positivity

end Franel
