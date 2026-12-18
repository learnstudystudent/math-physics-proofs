import FranelTables

/-! Generated from integer tables. The identities are checked by Lean. -/
namespace Franel
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem rem_far_id (x y d : ℚ) :
    remTerm (d*(x+1)) (d*(2+2*x+y)) d =
      d^13 * ((tab0 x y + 1854662*x^8*(x-1)^2) + (d-2)*tab1 x y +
        (d-2)^2*tab2 x y + (d-2)^3*tab3 x y + (d-2)^4*tab4 x y) := by
  rw [degree_id, hom0_id, hom1_id, hom2_id, hom3_id, hom4_id,
    tab0_id, tab1_id, tab2_id, tab3_id, tab4_id]
  ring

theorem far_pos {h p d : ℚ} (hh : d ≤ h) (hp : 2*h ≤ p) (hd : 2 ≤ d) :
    0 < remTerm h p d := by
  have h0 : 0 < d := by linarith
  let x := (h-d)/d
  let y := (p-2*h)/d
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hh) h0.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hp) h0.le
  have he := rem_far_id x y d
  have hx' : d*x = h-d := mul_div_cancel₀ _ h0.ne'
  have hy' : d*y = p-2*h := mul_div_cancel₀ _ h0.ne'
  rw [show d*(x+1) = h by linear_combination hx',
      show d*(2+2*x+y) = p by linear_combination 2*hx' + hy'] at he
  rw [he]
  have hs : 0 ≤ d-2 := sub_nonneg.mpr hd
  have ha := tab0_pos hx hy
  have hb := tab1_pos hx hy
  have hc := tab2_pos hx hy
  have hf := tab3_pos hx hy
  have hg := tab4_pos hx hy
  generalize d-2 = w at hs ⊢
  positivity

end Franel
