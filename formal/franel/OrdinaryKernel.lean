import FranelBinom

/-! A second-order certificate for ordinary binomial squares.
This gives a direct proof of the result of Chen--Tang--Wang--Yang
and also determines the only interior equality. -/
namespace OrdinarySquare

def scale (h _p : ℚ) := 2*h^2
def flow (h p y : ℚ) :=
  let a := p-h
  let T := (p-1)*a + p*(a-1)
  2*h*T*y - p*y*(y^2-1)

def symmTerm (h p d : ℚ) : ℚ :=
  let a := p-h
  p^2 * (((a+d)*(a+d-1))^2 + ((a-d)*(a-d-1))^2)
    - 2*(p-1)^2*((a+d)*(a-d))^2

def remTerm (h p d : ℚ) : ℚ :=
  let a := p-h
  scale h p * symmTerm h p d
    + ((a-d)*(h-d))^2 * flow h p (2*d+1)
    - ((a+d)*(h+d))^2 * flow h p (2*d-1)

def core (h p d : ℚ) :=
  h*(p-h)^2*(p-h+1) + d^2 * (4*h^2-h*p-h-3*p^2+2*p) + d^4 * (4*p-3)

theorem reduction (h p d : ℚ) : remTerm h p d = 8*p*d^2*core h p d := by
  unfold remTerm scale flow symmTerm core
  ring

theorem rem_even (h p d : ℚ) : remTerm h p (-d) = remTerm h p d := by
  rw [reduction,reduction]
  unfold core
  ring

theorem center (h p : ℚ) : remTerm h p 0 = 0 := by
  rw [reduction]
  ring

theorem one {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < core (x+1/2) (2*x+y+2) (1/2) := by
  have he : 2 * core (x+1/2) (2*x+y+2) (1/2) =
    2*x^4 + 6*x^3*y + 12*x^3 + 6*x^2*y^2 + 25*x^2*y + 20*x^2 +
      2*x*y^3 + 14*x*y^2 + 24*x*y + 12*x + y^3 + 4*y^2 + 5*y + 2 := by
    unfold core
    ring
  suffices hs : 0 < 2 * (core (x+1/2) (2*x+y+2) (1/2)) by linarith
  rw [he]
  positivity

theorem two {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x+y) :
    0 < core (x+1) (2*x+y+3) 1 := by
  have he : 2 * core (x+1) (2*x+y+3) 1 =
    2*x^4 + 6*x^3*y + 16*x^3 + 6*x^2*y^2 + 34*x^2*y + 26*x^2 +
      2*x*y^3 + 20*x*y^2 + 34*x*y + 6*x + 2*y^3 + 8*y^2 + 6*(x+y) := by
    unfold core
    ring
  suffices hs : 0 < 2 * (core (x+1) (2*x+y+3) 1) by linarith
  rw [he]
  positivity

theorem far {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < core (x+z+3/2) (2*x+2*z+y+4) (z+3/2) := by
  have he : 2 * core (x+z+3/2) (2*x+2*z+y+4) (z+3/2) =
    2*(x^2-2*z^2)^2 + 2*y*(x-2*z^2)^2 +
    6*x^3*y + 8*x^3*z + 20*x^3 + 6*x^2*y^2 + 18*x^2*y*z + 41*x^2*y + 28*x^2 +
    2*x*y^3 + 12*x*y^2*z + 26*x*y^2 + 8*x*y*z + 40*x*y + 16*x*z^4 + 64*x*z^3 +
    76*x*z^2 + 32*x*z + 16*x + 2*y^3*z + 3*y^3 + 8*y^2*z + 12*y^2 +
    28*y*z^3 + 26*y*z^2 + 7*y*z + 6*y + 16*z^5 + 96*z^4 + 252*z^3 + 278*z^2 +
    136*z + 24 := by
    unfold core
    ring
  suffices hs : 0 < 2 * (core (x+z+3/2) (2*x+2*z+y+4) (z+3/2)) by linarith
  rw [he]
  positivity

theorem right_pos {n k l : ℕ} (hkl : l < k) (hj : k+l ≤ n)
    (hne : ¬ (n = 2 ∧ k+l = 2)) :
    0 < remTerm (((k:ℚ)+l)/2) (n+1) (((k:ℚ)-l)/2) := by
  have hj' : (k:ℚ)+l ≤ n := by exact_mod_cast hj
  have hk : (l:ℚ) < k := by exact_mod_cast hkl
  have hl : 0 ≤ (l:ℚ) := by positivity
  have hy : 0 ≤ (n:ℚ)-(k+l) := sub_nonneg.mpr hj'
  rw [reduction]
  apply mul_pos
  · have hh : 0 < (k:ℚ)-l := by linarith
    positivity
  rcases (show k=l+1 ∨ k=l+2 ∨ l+3 ≤ k by omega) with h | h | h
  · have h' : (k:ℚ) = l+1 := by exact_mod_cast h
    have t := one hl hy
    rw [show (l:ℚ)+1/2 = ((k:ℚ)+l)/2 by linarith,
      show 2*(l:ℚ)+((n:ℚ)-(k+l))+2 = n+1 by linarith,
      show (1:ℚ)/2 = ((k:ℚ)-l)/2 by linarith] at t
    exact t
  · have h' : (k:ℚ) = l+2 := by exact_mod_cast h
    have hn' : (k:ℚ) < n := by exact_mod_cast (show k < n by omega)
    have t := two hl hy (by linarith)
    rw [show (l:ℚ)+1 = ((k:ℚ)+l)/2 by linarith,
      show 2*(l:ℚ)+((n:ℚ)-(k+l))+3 = n+1 by linarith] at t
    rwa [show ((k:ℚ)-l)/2 = 1 by linarith]
  · have h' : (l:ℚ)+3 ≤ k := by exact_mod_cast h
    let z := ((k:ℚ)-l-3)/2
    have hz : 0 ≤ z := by unfold z; linarith
    have t := far hl hy hz
    rw [show (l:ℚ)+z+3/2 = ((k:ℚ)+l)/2 by unfold z; linarith,
      show 2*(l:ℚ)+2*z+((n:ℚ)-(k+l))+4 = n+1 by unfold z; linarith,
      show z+3/2 = ((k:ℚ)-l)/2 by unfold z; linarith] at t
    exact t

end OrdinarySquare
