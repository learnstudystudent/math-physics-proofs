import IsingPeel

/-! A two-sided, ordering-dependent enclosure for the modulus of the normalized
partition function. The squared form avoids square roots and division at zero. -/
namespace Ising
open Finset Complex
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def Radii (V : Finset ι) (z : ι → ℂ) (r : ι → ℝ) : Prop :=
  ∀ i ∈ V, 0 ≤ r i ∧ r i < 1 ∧ normSq (z i) ≤ (r i)^2

omit [DecidableEq ι] in
theorem radii_inside {V : Finset ι} {z : ι → ℂ} {r : ι → ℝ}
    (hr : Radii V z r) : Inside V z := by
  intro i hi
  obtain ⟨h₀,h₁,hs⟩ := hr i hi
  exact lt_of_le_of_lt hs (by nlinarith)

theorem disk_squares {A w : ℂ} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hw : normSq w ≤ p^2 * normSq A) :
    (1-p)^2 * normSq A ≤ normSq (A+w) ∧ normSq (A+w) ≤ (1+p)^2 * normSq A := by
  rcases eq_or_lt_of_le hp with rfl | h
  · have hz : normSq w = 0 := le_antisymm (by simpa using hw) (normSq_nonneg _)
    rw [normSq_eq_zero] at hz
    simp [hz]
  have h1 : p * (normSq (A+w) - (1-p)^2 * normSq A) =
      normSq (p*A+w) + (1-p)*(p^2 * normSq A - normSq w) := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  have h2 : p * ((1+p)^2 * normSq A - normSq (A+w)) =
      normSq (p*A-w) + (1+p)*(p^2 * normSq A - normSq w) := by
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ h
    rw [h1]
    exact add_nonneg (normSq_nonneg _) (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hw))
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ h
    rw [h2]
    exact add_nonneg (normSq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hw))

theorem factor_range {V : Finset ι} {u : ι} (hu : u ∈ V) {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} {r : ι → ℝ} (hr : Radii V z r) :
    0 ≤ atten V u E * r u ∧ atten V u E * r u < 1 := by
  obtain ⟨_, hp, hq⟩ := strip_good V u E hE
  obtain ⟨hn, hl, _⟩ := hr u hu
  exact ⟨mul_nonneg hp hn, lt_of_le_of_lt (mul_le_of_le_one_left hn hq) hl⟩

theorem local_bound {V : Finset ι} {u : ι} (hu : u ∈ V) {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} {r : ι → ℝ} (hr : Radii V z r) :
    let p := atten V u E * r u
    (1-p)^2 * normSq (Z (V.erase u) E z) ≤ normSq (Z V E z) ∧
    normSq (Z V E z) ≤ (1+p)^2 * normSq (Z (V.erase u) E z) := by
  obtain ⟨B,hb,he⟩ := eliminate hu hE (radii_inside hr)
  obtain ⟨hn,hl⟩ := factor_range hu hE hr
  dsimp only
  rw [he]
  apply disk_squares hn hl.le
  rw [normSq_mul, normSq_mul, normSq_ofReal, mul_pow, ← pow_two]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hr u hu).2.2 (sq_nonneg _))
    hb (normSq_nonneg _) (by positivity)

/-- The list order is the order in which sites are set to plus.
Use sign -1 for the lower and +1 for the upper product. -/
def bound (E : List (Bond ι)) (r : ι → ℝ) (sign : ℝ) : List ι → ℝ
  | [] => 1
  | u :: L => (1 + sign * (atten (u :: L).toFinset u E * r u)) * bound E r sign L

/-- Finite-volume enclosure, in any elimination order. -/
theorem enclosure (L : List ι) (hL : L.Nodup) {E : List (Bond ι)} (hE : Good E)
    {z : ι → ℂ} {r : ι → ℝ} (hr : Radii L.toFinset z r) :
    0 < bound E r (-1) L ∧
    (bound E r (-1) L)^2 ≤ normSq (Z L.toFinset E z) ∧
    normSq (Z L.toFinset E z) ≤ (bound E r 1 L)^2 := by
  induction L with
  | nil => simp [bound]
  | cons u L ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hL
    have hu : u ∈ (u :: L).toFinset := by simp
    have ht : Radii L.toFinset z r := fun i hi =>
      hr i (by simp only [List.toFinset_cons]; exact mem_insert_of_mem hi)
    obtain ⟨hp,hlo,hhi⟩ := ih hd ht
    obtain ⟨h₁,h₂⟩ := local_bound hu hE hr
    have hv : (u :: L).toFinset.erase u = L.toFinset := by simp [hn]
    rw [hv] at h₁ h₂
    obtain ⟨_,hl⟩ := factor_range hu hE hr
    simp only [bound, neg_one_mul, ← sub_eq_add_neg, one_mul, mul_pow]
    exact ⟨mul_pos (sub_pos.mpr hl) hp,
      le_trans (mul_le_mul_of_nonneg_left hlo (sq_nonneg _)) h₁,
      le_trans h₂ (mul_le_mul_of_nonneg_left hhi (sq_nonneg _))⟩

/-- The product that ignores interactions is never larger than the ordered one. -/
theorem improvement (L : List ι) {E : List (Bond ι)} (hE : Good E)
    {z : ι → ℂ} {r : ι → ℝ} (hr : Radii L.toFinset z r) :
    0 < (L.map (fun u => 1-r u)).prod ∧
    (L.map (fun u => 1-r u)).prod ≤ bound E r (-1) L := by
  induction L with
  | nil => simp [bound]
  | cons u L ih =>
    have hu : u ∈ (u :: L).toFinset := by simp
    have ht : Radii L.toFinset z r := fun i hi =>
      hr i (by simp only [List.toFinset_cons]; exact mem_insert_of_mem hi)
    obtain ⟨hp,hle⟩ := ih ht
    have ha := (strip_good (u :: L).toFinset u E hE).2.2
    have hs := sub_pos.mpr (hr u hu).2.1
    have hw := sub_le_sub_left (mul_le_of_le_one_left (hr u hu).1 ha) 1
    simp only [List.map_cons, List.prod_cons, bound, neg_one_mul, ← sub_eq_add_neg]
    exact ⟨mul_pos hs hp, mul_le_mul hw hle hp.le (le_trans hs.le hw)⟩

end
end Ising

#check Ising.eliminate
#check Ising.enclosure
#check Ising.improvement
#print axioms Ising.eliminate
#print axioms Ising.enclosure
#print axioms Ising.improvement
