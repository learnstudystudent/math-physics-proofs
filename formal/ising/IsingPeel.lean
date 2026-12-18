import IsingCircle

/-!
Removing a site. Previously removed spins are fixed to plus.
A bond from the current site to a fixed spin contributes a real factor to
the site's activity. We record these factors before applying Lee–Yang.
-/
namespace Ising
open Finset Complex
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def atten (V : Finset ι) (u : ι) : List (Bond ι) → ℝ
  | [] => 1
  | e :: E =>
    if (e.u = u ∧ e.v ∉ V) ∨ (e.v = u ∧ e.u ∉ V)
    then e.t * atten V u E else atten V u E

def strip (V : Finset ι) (u : ι) : List (Bond ι) → List (Bond ι)
  | [] => []
  | e :: E =>
    if (e.u = u ∧ e.v ∉ V) ∨ (e.v = u ∧ e.u ∉ V)
    then strip V u E else e :: strip V u E

theorem strip_good (V : Finset ι) (u : ι) (E : List (Bond ι)) (hE : Good E) :
    Good (strip V u E) ∧ 0 ≤ atten V u E ∧ atten V u E ≤ 1 := by
  induction E with
  | nil => simp [strip, atten, Good]
  | cons e E ih =>
    have ht := hE e (by simp)
    obtain ⟨hg, hp, hq⟩ := ih (fun f hf => hE f (List.mem_cons_of_mem _ hf))
    rw [strip, atten]
    split
    · exact ⟨hg, mul_nonneg ht.1 hp, (mul_le_of_le_one_left hp ht.2).trans hq⟩
    · refine ⟨?_, hp, hq⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hy
      · exact ht
      · exact hg f hy

theorem weight_strip {V S : Finset ι} (hS : S ⊆ V) (u : ι) (E : List (Bond ι)) :
    weight E S =
      (if u ∈ S then (atten V u E : ℂ) else 1) * weight (strip V u E) S := by
  induction E with
  | nil => simp [weight, atten, strip]
  | cons e E ih =>
    rw [weight, ih, strip, atten]
    by_cases h : (e.u = u ∧ e.v ∉ V) ∨ (e.v = u ∧ e.u ∉ V)
    · simp only [h, ↓reduceIte]
      have hb : Bwt e S = (if u ∈ S then (e.t : ℂ) else 1) := by
        rcases h with ⟨hu,hv⟩ | ⟨hv,hu⟩
        · have hn : e.v ∉ S := fun hs => hv (hS hs)
          by_cases h : u ∈ S <;> simp [Bwt, hu, hn, h]
        · have hn : e.u ∉ S := fun hs => hu (hS hs)
          by_cases h : u ∈ S <;> simp [Bwt, hv, hn, h]
      rw [hb]
      by_cases h : u ∈ S <;> simp [h, mul_assoc]
    · simp only [h, ↓reduceIte]
      rw [weight]
      ring

theorem strip_amp (V : Finset ι) (u : ι) (E : List (Bond ι)) (z : ι → ℂ) :
    Z V E z = Z V (strip V u E) (amp z u (atten V u E)) := by
  unfold Z
  apply sum_congr rfl
  intro S hS
  rw [term_amp]
  unfold term
  rw [weight_strip (mem_powerset.mp hS) u E, mul_assoc]

theorem strip_erase (V : Finset ι) (u : ι) (E : List (Bond ι)) (z : ι → ℂ) :
    Z (V.erase u) (strip V u E) z = Z (V.erase u) E z := by
  unfold Z
  apply sum_congr rfl
  intro S hS
  have hs := mem_powerset.mp hS
  have hu : u ∉ S := fun h => (notMem_erase _ _) (hs h)
  unfold term
  rw [weight_strip (Subset.trans hs (erase_subset u V)) u E, ite_eq_right hu, one_mul]

def put (z : ι → ℂ) (u : ι) (s : ℂ) (i : ι) : ℂ := if i = u then s else z i

theorem put_inside {V : Finset ι} {z : ι → ℂ} (hz : Inside V z)
    (u : ι) {s : ℂ} (hs : normSq s < 1) : Inside V (put z u s) := by
  intro i hi
  unfold put
  split
  · exact hs
  · exact hz i hi

theorem amp_eq_put (z : ι → ℂ) (u : ι) (s : ℂ) : amp z u s = put z u (s*z u) := by
  funext i
  by_cases h : i = u
  · subst i; simp [amp, put]
  · simp [amp, put, h, Ne.symm h]

def coeffMinus (V : Finset ι) (u : ι) (E : List (Bond ι)) (z : ι → ℂ) : ℂ :=
  ∑ S ∈ (V.erase u).powerset, weight E (insert u S) * ∏ i ∈ S, z i

theorem put_exact {V : Finset ι} {u : ι} (hu : u ∈ V) (E : List (Bond ι)) (z : ι → ℂ)
    (s : ℂ) : Z V E (put z u s) = Z (V.erase u) E z + s*coeffMinus V u E z := by
  have hv : Z V E (put z u s) = Z (insert u (V.erase u)) E (put z u s) := by
    rw [insert_erase hu]
  rw [hv]
  unfold Z coeffMinus
  rw [Finset.sum_powerset_insert (notMem_erase u V), Finset.mul_sum]
  have he : ∀ S ∈ (V.erase u).powerset, (∏ i ∈ S, put z u s i) = ∏ i ∈ S, z i := by
    intro S hS
    apply prod_congr rfl
    intro i hi
    exact ite_eq_right (mem_erase.mp (mem_powerset.mp hS hi)).1
  congr 1
  · apply sum_congr rfl
    intro S hS
    unfold term
    rw [he S hS]
  · apply sum_congr rfl
    intro S hS
    have hn : u ∉ S := fun h => (notMem_erase _ _) (mem_powerset.mp hS h)
    unfold term
    rw [prod_insert hn, he S hS, show put z u s u = s by simp [put]]
    ring

theorem put_slice {V : Finset ι} {u : ι} (hu : u ∈ V) (E : List (Bond ι)) (z : ι → ℂ) :
    ∃ B : ℂ, ∀ s : ℂ, Z V E (put z u s) = Z (V.erase u) E z + s*B := by
  exact ⟨coeffMinus V u E z, put_exact hu E z⟩

theorem affine_open {A B : ℂ} (h : ∀ s : ℂ, normSq s < 1 → A+s*B ≠ 0) :
    normSq B ≤ normSq A := by
  by_contra! bad
  have hb := lt_of_le_of_lt (normSq_nonneg _) bad
  apply h (-A/B)
  · rw [normSq_div, normSq_neg]
    exact (div_lt_one hb).mpr bad
  rw [div_mul_cancel₀ _ (normSq_pos.mp hb), add_neg_cancel]

/-- A nondivisive form of the pinned-site coefficient estimate. -/
theorem eliminate {V : Finset ι} {u : ι} (hu : u ∈ V) {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} (hz : Inside V z) :
    ∃ B : ℂ, normSq B ≤ normSq (Z (V.erase u) E z) ∧
      Z V E z = Z (V.erase u) E z + ((atten V u E : ℂ)*z u)*B := by
  obtain ⟨B,h⟩ := put_slice hu (strip V u E) z
  refine ⟨B, ?_, ?_⟩
  · rw [← strip_erase V u E z]
    apply affine_open
    intro s hs
    rw [← h]
    exact inside_nonzero _ _ (strip_good V u E hE).1 _ (put_inside hz u hs)
  · rw [strip_amp V u E z, amp_eq_put, h, strip_erase]

end
end Ising
