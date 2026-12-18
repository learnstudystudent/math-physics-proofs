import IsingBase
import Mathlib.Tactic.FieldSimp

/-! Multivariate Lee–Yang nonvanishing, by adding one bond at a time.
The only geometric fact used is an open half-plane test on a complex affine map. -/
namespace Ising
open Finset Complex
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def dot (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im

theorem dot_flip (A B : ℂ) : dot (A+B) (A-B) = normSq A - normSq B := by
  simp only [dot, add_re, add_im, sub_re, sub_im, normSq_apply]
  ring

theorem dot_symm (x y : ℂ) : dot x y = dot y x := by
  unfold dot
  ring

theorem dot_add (x y v : ℂ) : dot (x+y) v = dot x v + dot y v := by
  simp only [dot, add_re, add_im]
  ring

theorem dot_scale (t : ℝ) (x v : ℂ) : dot (t*x) v = t * dot x v := by
  simp only [dot, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

theorem affine_bound {A B : ℂ} (h : ∀ s : ℂ, normSq s ≤ 1 → A+s*B ≠ 0) :
    normSq B < normSq A := by
  have ha : A ≠ 0 := by simpa using h 0 (by simp)
  by_contra! bad
  have hb := lt_of_lt_of_le (normSq_pos.mpr ha) bad
  apply h (-A/B)
  · rw [normSq_div, normSq_neg]
    exact (div_le_one hb).mpr bad
  rw [div_mul_cancel₀ _ (normSq_pos.mp hb), add_neg_cancel]

theorem separated {V : Finset ι} {E : List (Bond ι)}
    (h : ∀ z, Inside V z → Z V E z ≠ 0) {z : ι → ℂ} (hz : Inside V z) (u : ι) :
    0 < dot (Z V E z) (Z V E (flip z u)) := by
  obtain ⟨A,B,he⟩ := slice V E z u
  have hb : normSq B < normSq A := by
    apply affine_bound
    intro s hs
    rw [← he]
    exact h _ (amp_inside hz u hs)
  have hu : amp z u 1 = z := by funext i; simp [amp]
  have e1 := he 1
  rw [hu, one_mul] at e1
  unfold flip
  rw [e1, he, neg_one_mul, ← sub_eq_add_neg, dot_flip]
  exact sub_pos.mpr hb

/-- Arbitrary finite graphs, site-dependent complex activities and ferromagnetic bonds. -/
theorem inside_nonzero (V : Finset ι) (E : List (Bond ι)) (hE : Good E) :
    ∀ z : ι → ℂ, Inside V z → Z V E z ≠ 0 := by
  induction E with
  | nil =>
    intro z hz
    rw [Z_nil]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have h := hz i hi
    intro he
    have hi' : z i = -1 := by linear_combination he
    rw [hi', normSq_neg, normSq_one] at h
    exact lt_irrefl _ h
  | cons e E ih =>
    intro z hz hbad
    have ht := hE e (by simp)
    have ih' := ih (fun f hf => hE f (List.mem_cons_of_mem _ hf))
    let v := Z V E (flip z e.u)
    have hx : 0 < dot (Z V E z) v := separated ih' hz e.u
    have hy : 0 < dot (Z V E (flip (flip z e.u) e.v)) v := by
      rw [dot_symm]
      exact separated ih' (flip_inside hz e.u) e.v
    have hp := add_pos_of_pos_of_nonneg
      (mul_pos (show 0 < 1+e.t by linarith [ht.1]) hx)
      (mul_nonneg (sub_nonneg.mpr ht.2) hy.le)
    rw [← dot_scale, ← dot_scale, ← dot_add, ← edge_identity, hbad, mul_zero] at hp
    simp [dot] at hp

/-- On a graph with both endpoints present, reversing every spin preserves the cut. -/
theorem cut_complement {V : Finset ι} (E : List (Bond ι)) (hE : Internal V E)
    (S : Finset ι) : weight E (V \ S) = weight E S := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have hh := hE e (by simp)
    have hw : Bwt e (V \ S) = Bwt e S := by
      by_cases hu : e.u ∈ S <;> by_cases hv : e.v ∈ S <;>
        simp [Bwt, mem_sdiff, hh.1, hh.2, hu, hv]
    rw [weight, weight, hw, ih (fun f hf => hE f (List.mem_cons_of_mem _ hf))]

theorem reversal {V : Finset ι} {E : List (Bond ι)} (hE : Internal V E)
    {z : ι → ℂ} (hz : ∀ v ∈ V, z v ≠ 0) :
    Z V E z = (∏ v ∈ V, z v) * Z V E (fun v => (z v)⁻¹) := by
  unfold Z
  rw [Finset.mul_sum]
  refine (Finset.sum_bij' (fun S _ => V \ S) (fun S _ => V \ S)
    (fun S _ => mem_powerset.mpr sdiff_subset)
    (fun S _ => mem_powerset.mpr sdiff_subset) ?_ ?_ ?_)
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · intro S hS
    have ht := mem_powerset.mp hS
    have he := prod_sdiff (f := z) ht
    have hn : (∏ i ∈ V \ S, z i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hz i (mem_sdiff.mp hi).1)
    unfold term
    rw [cut_complement E hE, prod_inv_distrib, ← he]
    field_simp

theorem outside_nonzero {V : Finset ι} {E : List (Bond ι)}
    (hE : Good E) (hV : Internal V E) {z : ι → ℂ}
    (hz : ∀ i ∈ V, 1 < normSq (z i)) : Z V E z ≠ 0 := by
  have hn : ∀ i ∈ V, z i ≠ 0 :=
    fun i hi => normSq_pos.mp (lt_trans zero_lt_one (hz i hi))
  rw [reversal hV hn]
  refine mul_ne_zero (prod_ne_zero_iff.mpr hn) (inside_nonzero V E hE _ ?_)
  intro i hi
  rw [normSq_inv]
  exact inv_lt_one_of_one_lt₀ (hz i hi)

/-- The Lee–Yang unit circle theorem, with the normalized finite spin sum. -/
theorem circle {V : Finset ι} {E : List (Bond ι)}
    (hE : Good E) (hV : Internal V E) {z : ℂ}
    (h : Z V E (fun _ => z) = 0) : normSq z = 1 := by
  rcases lt_trichotomy (normSq z) 1 with hi | he | ho
  · exact False.elim (inside_nonzero V E hE _ (fun _ _ => hi) h)
  · exact he
  · exact False.elim (outside_nonzero hE hV (fun _ _ => ho) h)

end
end Ising

#check Ising.inside_nonzero
#check Ising.outside_nonzero
#check Ising.circle
#print axioms Ising.inside_nonzero
#print axioms Ising.outside_nonzero
#print axioms Ising.circle
