import IsingClosed

/-! Closed disks, including sites on the unit circle. A positive product is a
certificate of nonvanishing even when some of the input radii are one. -/
namespace Ising
open Finset Complex
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def Disks (V : Finset ι) (z : ι → ℂ) (r : ι → ℝ) : Prop :=
  ∀ i ∈ V, 0 ≤ r i ∧ r i ≤ 1 ∧ normSq (z i) ≤ (r i)^2

omit [DecidableEq ι] in
theorem disks_closed {V : Finset ι} {z : ι → ℂ} {r : ι → ℝ}
    (hr : Disks V z r) : Closed V z := by
  intro i hi
  obtain ⟨h₀,h₁,hs⟩ := hr i hi
  exact le_trans hs (by nlinarith)

theorem factor_closed {V : Finset ι} {u : ι} (hu : u ∈ V) {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} {r : ι → ℝ} (hr : Disks V z r) :
    0 ≤ atten V u E * r u ∧ atten V u E * r u ≤ 1 := by
  obtain ⟨_, hp, hq⟩ := strip_good V u E hE
  obtain ⟨hn, hl, _⟩ := hr u hu
  exact ⟨mul_nonneg hp hn, le_trans (mul_le_of_le_one_left hn hq) hl⟩

theorem step_closed {V : Finset ι} {u : ι} (hu : u ∈ V) {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} {r : ι → ℝ} (hr : Disks V z r) :
    let p := atten V u E * r u
    (1-p)^2 * normSq (Z (V.erase u) E z) ≤ normSq (Z V E z) ∧
    normSq (Z V E z) ≤ (1+p)^2 * normSq (Z (V.erase u) E z) := by
  obtain ⟨B,hb,he⟩ := eliminate_closed hu hE (disks_closed hr)
  obtain ⟨hn,hl⟩ := factor_closed hu hE hr
  dsimp only
  rw [he]
  apply disk_squares hn hl
  rw [normSq_mul, normSq_mul, normSq_ofReal, mul_pow, ← pow_two]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hr u hu).2.2 (sq_nonneg _))
    hb (normSq_nonneg _) (by positivity)

/-- Finite-volume enclosure, in any elimination order. -/
theorem closed_enclosure (L : List ι) (hL : L.Nodup) {E : List (Bond ι)} (hE : Good E)
    {z : ι → ℂ} {r : ι → ℝ} (hr : Disks L.toFinset z r) :
    0 ≤ bound E r (-1) L ∧
    (bound E r (-1) L)^2 ≤ normSq (Z L.toFinset E z) ∧
    normSq (Z L.toFinset E z) ≤ (bound E r 1 L)^2 := by
  induction L with
  | nil => simp [bound]
  | cons u L ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hL
    have hu : u ∈ (u :: L).toFinset := by simp
    have ht : Disks L.toFinset z r := fun i hi =>
      hr i (by simp only [List.toFinset_cons]; exact mem_insert_of_mem hi)
    obtain ⟨hp,hlo,hhi⟩ := ih hd ht
    obtain ⟨h₁,h₂⟩ := step_closed hu hE hr
    have hv : (u :: L).toFinset.erase u = L.toFinset := by simp [hn]
    rw [hv] at h₁ h₂
    obtain ⟨_,hl⟩ := factor_closed hu hE hr
    simp only [bound, neg_one_mul, ← sub_eq_add_neg, one_mul, mul_pow]
    exact ⟨mul_nonneg (sub_nonneg.mpr hl) hp,
      le_trans (mul_le_mul_of_nonneg_left hlo (sq_nonneg _)) h₁,
      le_trans h₂ (mul_le_mul_of_nonneg_left hhi (sq_nonneg _))⟩

/-- An ordering condition that guarantees a strictly positive lower bound. -/
def Rooted (E : List (Bond ι)) (r : ι → ℝ) : List ι → Prop
  | [] => True
  | u :: L => atten (u :: L).toFinset u E * r u < 1 ∧ Rooted E r L

theorem rooted_pos {L : List ι} {E : List (Bond ι)} {r : ι → ℝ}
    (h : Rooted E r L) : 0 < bound E r (-1) L := by
  induction L with
  | nil => simp [bound]
  | cons u L ih =>
    rw [Rooted] at h
    rw [bound, neg_one_mul, ← sub_eq_add_neg]
    exact mul_pos (sub_pos.mpr h.1) (ih h.2)

theorem closed_nonzero (L : List ι) (hL : L.Nodup) {E : List (Bond ι)} (hE : Good E)
    {z : ι → ℂ} {r : ι → ℝ} (hr : Disks L.toFinset z r) (h : Rooted E r L) :
    Z L.toFinset E z ≠ 0 := by
  have hl := (closed_enclosure L hL hE hr).2.1
  exact normSq_pos.mp (lt_of_lt_of_le (pow_pos (rooted_pos h) 2) hl)

theorem closed_disk {V : Finset ι} {u : ι} (hu : u ∈ V) {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} (hz : Closed V z) :
    normSq (Z V E z - Z (V.erase u) E z) ≤ normSq (Z (V.erase u) E z) := by
  obtain ⟨B,hb,he⟩ := eliminate_closed hu hE hz
  obtain ⟨_,ha,ht⟩ := strip_good V u E hE
  rw [he, add_sub_cancel_left, normSq_mul, normSq_mul, normSq_ofReal]
  have hm := le_trans (mul_le_of_le_one_left (normSq_nonneg _) (by nlinarith : atten V u E * atten V u E ≤ 1))
    (hz u hu)
  exact le_trans (mul_le_of_le_one_left (normSq_nonneg _) hm) hb

end
end Ising

#check Ising.closed_enclosure
#check Ising.closed_nonzero
#print axioms Ising.closed_enclosure
#print axioms Ising.closed_nonzero
#print axioms Ising.closed_disk
