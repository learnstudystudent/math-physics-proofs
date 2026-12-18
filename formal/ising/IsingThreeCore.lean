import IsingExample
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Real algebra for a normalized reciprocal cubic. We give a short least-upper-bound
proof of the one existence claim to keep the analysis dependencies small.
-/
namespace Ising.Three
open Complex
noncomputable section

theorem small_square {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    ∃ y : ℝ, 0 < y ∧ y^2=x := by
  let S : Set ℝ := {t | 0 ≤ t ∧ t^2 ≤ x}
  have hmem : x ∈ S := ⟨hx.le,by nlinarith⟩
  have hb : (1:ℝ) ∈ upperBounds S := by
    intro t ht
    have ht' : t^2 ≤ x := ht.2
    nlinarith
  obtain ⟨y, hy⟩ := Real.exists_isLUB (show S.Nonempty from ⟨x,hmem⟩) ⟨1,hb⟩
  have h1 := hy.2 hb
  have h0 : 0 < y := hx.trans_le (hy.1 hmem)
  refine ⟨y,h0,le_antisymm ?_ ?_⟩
  · by_contra! hh
    let d := (y^2-x)/4
    have hd : 0 < d := by unfold d; linarith
    have hy' : 0 ≤ y-d := by unfold d; nlinarith
    have hs : x < (y-d)^2 := by
      have he : y^2 = x+4*d := by unfold d; ring
      nlinarith [mul_le_mul_of_nonneg_right h1 hd.le,sq_nonneg d]
    have hsub : y-d ∈ upperBounds S := by
      intro t ht
      have ht' : t^2 ≤ x := ht.2
      by_contra! he
      exact (not_lt_of_ge ht') (hs.trans (pow_lt_pow_left₀ he hy' (by decide)))
    exact (not_lt_of_ge (hy.2 hsub)) (by linarith)
  · by_contra! hh
    let d := (x-y^2)/4
    have hd : 0 < d := by unfold d; linarith
    have hdl : d ≤ 1 := by unfold d; nlinarith
    have hp : y+d ∈ S := by
      have he : x = y^2+4*d := by unfold d; ring
      exact ⟨by linarith,by nlinarith [mul_le_mul_of_nonneg_right h1 hd.le,
        mul_le_mul_of_nonneg_right hdl hd.le]⟩
    exact (not_lt_of_ge (hy.1 hp)) (by linarith)

/-- For reciprocal cubics, the argument s is the sum of the three singleton weights. -/
def P (s : ℝ) (z : ℂ) := (z+1)*(z^2+((s:ℂ)-1)*z+1)

def spectrum (s : ℝ) : Set ℝ :=
  { d | ∃ z w : ℂ, P s z = 0 ∧ P s w = 0 ∧ z ≠ w ∧ normSq (z-w) = d }

theorem conjugate_pair {s : ℝ} (hs : 0 ≤ s) (hu : s < 3) :
    ∃ z w : ℂ, (∀ t : ℂ, P s t = 0 ↔ t = -1 ∨ t = z ∨ t = w) ∧
      normSq (z - -1) = 3-s ∧ normSq (w - -1) = 3-s ∧
      normSq (z-w) = (3-s)*(1+s) := by
  let x := (1-s)/2
  have hx : -1 < x := by unfold x; linarith
  have hx' : x < 1 := by unfold x; linarith
  obtain ⟨y,_,hy⟩ := small_square (show 0 < 1-x^2 by nlinarith)
    (show 1-x^2 ≤ 1 by nlinarith)
  let z : ℂ := x + (y:ℂ)*I
  let w : ℂ := x - (y:ℂ)*I
  have hsum : z+w = 1-(s:ℂ) := by
    unfold z w x
    push_cast
    ring
  have hprod : z*w = 1 := by
    have hy' : (x:ℂ)^2+(y:ℂ)^2=1 := by
      exact_mod_cast (show x^2+y^2=1 by linarith)
    unfold z w
    rw [← sq_sub_sq, mul_pow, Complex.I_sq]
    linear_combination hy'
  have hx2 : 2*x = 1-s := by unfold x; ring
  refine ⟨z,w,?_,?_,?_,?_⟩
  · intro t
    have he : P s t = (t+1)*((t-z)*(t-w)) := by
      unfold P
      rw [show (t-z)*(t-w) = t^2 - (z+w)*t + z*w by ring,hsum,hprod]
      ring
    rw [he,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
  · simp [z,normSq_apply]
    nlinarith
  · simp [w,normSq_apply]
    nlinarith
  · simp [z,w,normSq_apply]
    unfold x at hy
    nlinarith

theorem spectrum_eq {s : ℝ} (hs : 0 ≤ s) (hu : s < 3) :
    spectrum s = {3-s, (3-s)*(1+s)} := by
  obtain ⟨z,w,hh,hz,hw,hzw⟩ := conjugate_pair hs hu
  have hp : 0 < 3-s := by linarith
  have hne : z ≠ -1 := sub_ne_zero.mp (normSq_pos.mp (hz.symm ▸ hp))
  have hne' : z ≠ w :=
    sub_ne_zero.mp (normSq_pos.mp (by rw [hzw]; positivity))
  have hz' : P s z = 0 := (hh z).mpr (by simp)
  have hw' : P s w = 0 := (hh w).mpr (by simp)
  have ht : P s (-1) = 0 := (hh _).mpr (.inl rfl)
  ext d
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨u,v,hu',hv',hne'',rfl⟩
    have rev (a b : ℂ) : normSq (a-b) = normSq (b-a) := by
      rw [← normSq_neg,neg_sub]
    rcases (hh u).mp hu' with rfl | rfl | rfl <;>
      rcases (hh v).mp hv' with rfl | rfl | rfl <;>
      first | exact (hne'' rfl).elim | exact .inl hz | exact .inl hw | exact .inr hzw
            | exact .inl ((rev _ _).trans hz) | exact .inl ((rev _ _).trans hw)
            | exact .inr ((rev _ _).trans hzw)
  · rintro (rfl | rfl)
    · exact ⟨z,-1,hz',ht,hne,hz⟩
    · exact ⟨z,w,hz',hw',hne',hzw⟩

theorem nearest {s : ℝ} (hs : 0 ≤ s) (hu : s < 3) :
    IsLeast (spectrum s) (3-s) := by
  rw [spectrum_eq hs hu]
  constructor
  · exact Set.mem_insert _ _
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> nlinarith

end
end Ising.Three
