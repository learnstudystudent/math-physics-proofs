import FranelFar
import FranelNear

/-! Integer and half-integer index regions of the ordinary binomial family. -/
namespace Franel

theorem right_pos {n k l : ℕ} (hn : 9 ≤ n) (hlo : 0 < k+l)
    (hj : k+l ≤ n) (hne : k+l ≠ 2) (hkl : l ≤ k) :
    0 < remTerm (((k:ℚ)+l)/2) (n+1) (((k:ℚ)-l)/2) := by
  have hn' : 9 ≤ (n:ℚ) := by exact_mod_cast hn
  have hj' : (k:ℚ)+l ≤ n := by exact_mod_cast hj
  have hp' : 0 < (k:ℚ)+l := by exact_mod_cast hlo
  have hl : 0 ≤ (l:ℚ) := by positivity
  have hy : 0 ≤ (n:ℚ)-(k+l) := sub_nonneg.mpr hj'
  have hn9 : 0 ≤ (n:ℚ)-9 := sub_nonneg.mpr hn'
  rcases (show k=l ∨ k=l+1 ∨ k=l+2 ∨ k=l+3 ∨ l+4 ≤ k by omega)
    with h | h | h | h | h
  · subst k
    rw [sub_self, zero_div]
    exact center_pos (by linarith) (by linarith)
  · have hk : (k:ℚ) = l+1 := by exact_mod_cast h
    have t := one_pos hl hy
    rw [show (l:ℚ)+1/2 = ((k:ℚ)+l)/2 by linarith,
      show 2*(l:ℚ)+((n:ℚ)-(k+l))+2 = n+1 by linarith,
      show (1:ℚ)/2 = ((k:ℚ)-l)/2 by linarith] at t
    exact t
  · have hk : (k:ℚ) = l+2 := by exact_mod_cast h
    by_cases ha : 2 ≤ l
    · have hq : 2 ≤ (l:ℚ) := by exact_mod_cast ha
      have t := two_pos (sub_nonneg.mpr hq) hy
      rw [show (l:ℚ)-2+3 = ((k:ℚ)+l)/2 by linarith,
        show 2*((l:ℚ)-2)+((n:ℚ)-(k+l))+7 = n+1 by linarith] at t
      rw [show ((k:ℚ)-l)/2 = 1 by linarith]
      exact t
    · have hl' : (l:ℚ) = 1 := by exact_mod_cast (show l=1 by omega)
      have t := jFour_pos hn9
      rw [show (n:ℚ)-9+10 = n+1 by ring] at t
      rw [show ((k:ℚ)-l)/2 = 1 by linarith, show ((k:ℚ)+l)/2 = 2 by linarith]
      exact t
  · have hk : (k:ℚ) = l+3 := by exact_mod_cast h
    rw [show ((k:ℚ)-l)/2 = 3/2 by linarith]
    by_cases ha : 3 ≤ l
    · have hq : 3 ≤ (l:ℚ) := by exact_mod_cast ha
      have t := three_pos (sub_nonneg.mpr hq) hy
      rw [show (l:ℚ)-3+9/2 = ((k:ℚ)+l)/2 by linarith,
        show 2*((l:ℚ)-3)+((n:ℚ)-(k+l))+10 = n+1 by linarith] at t
      exact t
    · have hp : (n:ℚ)+1 = (n:ℚ)-9+10 := by ring
      rw [hp]
      rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with h | h | h
      · have ho : (l:ℚ)=0 := by exact_mod_cast h
        rw [show ((k:ℚ)+l)/2 = 3/2 by linarith]
        exact jThree_pos hn9
      · have ho : (l:ℚ)=1 := by exact_mod_cast h
        rw [show ((k:ℚ)+l)/2 = 5/2 by linarith]
        exact jFive_pos hn9
      · have ho : (l:ℚ)=2 := by exact_mod_cast h
        rw [show ((k:ℚ)+l)/2 = 7/2 by linarith]
        exact jSeven_pos hn9
  · have hk : (l:ℚ)+4 ≤ k := by exact_mod_cast h
    exact far_pos (by linarith) (by linarith) (by linarith)

theorem inside_pos {n k l : ℕ} (hn : 9 ≤ n) (hlo : 0 < k+l)
    (hj : k+l ≤ n) (hne : k+l ≠ 2) :
    0 < remTerm (((k:ℚ)+l)/2) (n+1) (((k:ℚ)-l)/2) := by
  rcases le_total l k with h | h
  · exact right_pos hn hlo hj hne h
  · rw [add_comm (k:ℚ),show ((k:ℚ)-l)/2 = -(((l:ℚ)-k)/2) by ring,rem_even]
    exact right_pos hn (by omega) (by omega) (by omega) h

end Franel
