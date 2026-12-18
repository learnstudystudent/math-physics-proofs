import SquareInterior
import SquareEdge

/-! Exact signs on both half-integer index domains. -/
namespace SunSquare

theorem inside_pos_right {n k l : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hlk : l ≤ k) (hj : 0 < k+l) :
    0 < remTerm (((k:ℚ)+l)/2) n (((k:ℚ)-l)/2) := by
  have hk : (k:ℚ) ≤ n := by exact_mod_cast hkn
  have hl : (0:ℚ) ≤ l := by positivity
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hj' : (0:ℚ) < (k:ℚ) + l := by exact_mod_cast hj
  rcases Nat.eq_or_lt_of_le hlk with h | h
  · subst k
    rw [sub_self,zero_div]
    exact center_pos (by linarith) hn'
  have hk' : (l:ℚ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
  let z := ((k:ℚ)-l)/2-1/2
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have t := interior_pos hl (sub_nonneg.mpr hk) hz
  rw [show (l:ℚ)+z+1/2 = ((k:ℚ)+l)/2 by dsimp [z]; ring,
      show (l:ℚ)+((n:ℚ)-k)+2*z+1 = n by dsimp [z]; ring,
      show z+1/2 = ((k:ℚ)-l)/2 by dsimp [z]; ring] at t
  exact t

theorem inside_pos {n k l : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hln : l ≤ n) (hj : 0 < k+l) :
    0 < remTerm (((k:ℚ)+l)/2) n (((k:ℚ)-l)/2) := by
  rcases le_total l k with h | h
  · exact inside_pos_right hn hkn h hj
  · rw [add_comm (k:ℚ), show ((k:ℚ)-l)/2 = -(((l:ℚ)-k)/2) by ring, rem_even]
    exact inside_pos_right hn hln h (by omega)

theorem truncated_pos {n x : ℕ} (hn : 1 < n) (hx : x < n) :
    0 < endTerm (((n:ℚ)+x)/2) n := by
  have hx' : (x:ℚ) + 1 ≤ n := by exact_mod_cast (show x+1 ≤ n by omega)
  have hn' : (1:ℚ) < n := by exact_mod_cast hn
  let y := ((n:ℚ) - x - 1)/2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hp : 0 < (x:ℚ) ∨ 0 < y := by
    by_cases h : 0 < (x:ℚ)
    · exact Or.inl h
    · right; dsimp [y]; linarith
  have h := edge_pos (show 0 ≤ (x:ℚ) by positivity) hy hp
  rw [show (x:ℚ)+y+1/2 = ((n:ℚ)+x)/2 by dsimp [y]; ring,
      show (x:ℚ)+2*y+1 = n by dsimp [y]; ring] at h
  exact h

end SunSquare
