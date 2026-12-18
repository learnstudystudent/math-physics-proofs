import IsingThree

/-!
Sharp uniform estimate for a connected three-site model.
The minimum ranges over both graphs and distinct pairs of roots.
-/
namespace Ising.Three
open Finset Complex Polynomial
open Ising.Example (V)
noncomputable section

theorem two_small {E : List (Bond ℕ)} (he : Good E) (hv : Internal V E)
    {t : ℝ} (hc : ConnectedAt V E t) :
    let a := pair 0 1 E
    let b := pair 1 2 E
    let c := pair 2 0 E
    (a ≤ t ∧ b ≤ t) ∨ (b ≤ t ∧ c ≤ t) ∨ (c ≤ t ∧ a ≤ t) := by
  have h (i : ℕ) (hi : ({i}:Finset ℕ) ⊂ V) :
      ∃ e ∈ E, ((e.u = i ∧ e.v ≠ i) ∨ (e.v = i ∧ e.u ≠ i)) ∧ e.t ≤ t := by
    obtain ⟨u,hu,e,he',he'',ht⟩ := hc {i} hi (singleton_nonempty i)
    rw [mem_singleton] at hu
    subst u
    exact ⟨e,he',by simpa [Crosses] using he'',ht⟩
  have h0 : pair 0 1 E ≤ t ∨ pair 2 0 E ≤ t := by
    obtain ⟨e,hm,hc',ht⟩ := h 0 (by decide)
    have hv' := hv e hm
    simp [V] at hv'
    rcases (show between 0 1 e ∨ between 2 0 e by unfold between; omega) with ha | ha
    · exact .inl ((pair_le he hm ha).trans ht)
    · exact .inr ((pair_le he hm ha).trans ht)
  have h1 : pair 1 2 E ≤ t ∨ pair 0 1 E ≤ t := by
    obtain ⟨e,hm,hc',ht⟩ := h 1 (by decide)
    have hv' := hv e hm
    simp [V] at hv'
    rcases (show between 1 2 e ∨ between 0 1 e by unfold between; omega) with ha | ha
    · exact .inl ((pair_le he hm ha).trans ht)
    · exact .inr ((pair_le he hm ha).trans ht)
  have h2 : pair 2 0 E ≤ t ∨ pair 1 2 E ≤ t := by
    obtain ⟨e,hm,hc',ht⟩ := h 2 (by decide)
    have hv' := hv e hm
    simp [V] at hv'
    rcases (show between 2 0 e ∨ between 1 2 e by unfold between; omega) with ha | ha
    · exact .inl ((pair_le he hm ha).trans ht)
    · exact .inr ((pair_le he hm ha).trans ht)
  dsimp only
  by_cases hab : pair 0 1 E ≤ t
  · rcases h2 with ha | hb
    · exact .inr (.inr ⟨ha,hab⟩)
    · exact .inl ⟨hab,hb⟩
  exact .inr (.inl ⟨h1.resolve_right hab,h0.resolve_left hab⟩)

theorem ceiling {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hat : a ≤ t) (hbt : b ≤ t) (hc : c ≤ 1) :
    sumW a b c ≤ t^2+2*t ∧
    (sumW a b c = t^2+2*t ↔ a = t ∧ b = t ∧ (c = 1 ∨ t = 0)) := by
  have ht := ha.trans hat
  have h1 := mul_le_mul hat hbt hb ht
  have h2 : b*c ≤ b := mul_le_of_le_one_right hb hc
  have h3 : c*a ≤ a := mul_le_of_le_one_left ha hc
  unfold sumW
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    have he1 : a=t := by linarith
    have he2 : b=t := by linarith
    refine ⟨he1,he2,?_⟩
    have hz : (c-1)*t=0 := by
      rw [he1,he2] at he
      linarith
    rwa [mul_eq_zero,sub_eq_zero] at hz
  · rintro ⟨rfl,rfl,rfl | rfl⟩ <;> ring

def sharp (t : ℝ) := (1-t)*(3+t)

def extremal (E : List (Bond ℕ)) (t : ℝ) : Prop :=
  let a := pair 0 1 E
  let b := pair 1 2 E
  let c := pair 2 0 E
  (a=t ∧ b=t ∧ (c=1 ∨ t=0)) ∨ (b=t ∧ c=t ∧ (a=1 ∨ t=0)) ∨
    (c=t ∧ a=t ∧ (b=1 ∨ t=0))

theorem sigma_bound {E : List (Bond ℕ)} (he : Good E) (hv : Internal V E)
    {t : ℝ} (hc : ConnectedAt V E t) :
    sigma E ≤ t^2 + 2*t ∧ (sigma E = t^2+2*t ↔ extremal E t) := by
  obtain ⟨ha,ha'⟩ := pair_good 0 1 he
  obtain ⟨hb,hb'⟩ := pair_good 1 2 he
  obtain ⟨hd,hd'⟩ := pair_good 2 0 he
  have h : sigma E ≤ t^2+2*t ∧ (sigma E = t^2+2*t → extremal E t) := by
    rcases two_small he hv hc with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have q := ceiling ha hb h1 h2 hd'
      exact ⟨q.1,fun w => .inl (q.2.mp w)⟩
    · have q := ceiling hb hd h1 h2 ha'
      rw [show sumW (pair 1 2 E) (pair 2 0 E) (pair 0 1 E) = sigma E by
        unfold sigma sumW; ring] at q
      exact ⟨q.1,fun w => .inr (.inl (q.2.mp w))⟩
    · have q := ceiling hd ha h1 h2 hb'
      rw [show sumW (pair 2 0 E) (pair 0 1 E) (pair 1 2 E) = sigma E by
        unfold sigma sumW; ring] at q
      exact ⟨q.1,fun w => .inr (.inr (q.2.mp w))⟩
  refine ⟨h.1,h.2,?_⟩
  unfold extremal sigma sumW
  dsimp only
  rintro (⟨h1,h2,h3 | h3⟩ | ⟨h1,h2,h3 | h3⟩ | ⟨h1,h2,h3 | h3⟩) <;>
    rw [h1,h2,h3] <;> ring

theorem sharp_gap {E : List (Bond ℕ)} (he : Good E) (hv : Internal V E)
    {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) (hc : ConnectedAt V E t) :
    (∀ d ∈ distances E, sharp t ≤ d) ∧ (sharp t ∈ distances E ↔ extremal E t) := by
  obtain ⟨hb,hiff⟩ := sigma_bound he hv hc
  have hp : 0 < (1-t)*(3+t) := mul_pos (by linarith) (by linarith)
  obtain ⟨hmin,hbound⟩ := exact_minimum he hv (by linarith)
  unfold sharp
  refine ⟨fun d hd => by linarith [show 3 - sigma E ≤ d from hbound hd],?_⟩
  constructor
  · intro h
    exact hiff.mp (by linarith [show 3 - sigma E ≤ (1-t)*(3+t) from hbound h])
  intro h
  rwa [show (1-t)*(3+t) = 3-sigma E by linarith [hiff.mpr h]]

end
end Ising.Three
