import IsingGap

/-! A strictly ferromagnetic spanning subgraph suffices.
The connectivity hypothesis is the finite cut characterization. -/
namespace Ising
open Finset Complex Polynomial
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def Crosses (S : Finset ι) (u : ι) (e : Bond ι) : Prop :=
  (e.u = u ∧ e.v ∉ S) ∨ (e.v = u ∧ e.u ∉ S)

/-- Each nonempty proper cut contains an edge of weight at most t. -/
def ConnectedAt (V : Finset ι) (E : List (Bond ι)) (t : ℝ) : Prop :=
  ∀ S : Finset ι, S ⊂ V → S.Nonempty →
    ∃ u ∈ S, ∃ e ∈ E, Crosses S u e ∧ e.t ≤ t

theorem atten_le {V : Finset ι} {u : ι} {E : List (Bond ι)} (he : Good E)
    {e : Bond ι} (h : e ∈ E) (hx : Crosses V u e) : atten V u E ≤ e.t := by
  induction E with
  | nil => simp at h
  | cons f E ih =>
    have hg : Good E := fun b hb => he b (List.mem_cons_of_mem _ hb)
    have hn := (strip_good V u E hg).2
    have ht := he f (by simp)
    rcases List.mem_cons.mp h with rfl | h
    · unfold Crosses at hx
      rw [atten, ite_eq_left hx]
      exact mul_le_of_le_one_right ht.1 hn.2
    · rw [atten]
      split
      · exact le_trans (mul_le_of_le_one_left hn.1 ht.2) (ih hg h)
      · exact ih hg h

theorem cut_order {V : Finset ι} {E : List (Bond ι)} (he : Good E)
    {t : ℝ} (ht : t < 1) (hc : ConnectedAt V E t) (S : Finset ι) (hs : S ⊂ V) :
    ∃ L : List ι, L.Nodup ∧ L.toFinset = S ∧ Rooted E (fun _ => 1) L ∧
      (1-t)^S.card ≤ bound E (fun _ => 1) (-1) L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨u,hu,e,he',hx,hq⟩ := hc S hs hn
      have hlt := erase_ssubset hu
      obtain ⟨L,hd,hl,hr,hb⟩ := ih _ hlt (lt_trans hlt hs)
      have ha := le_trans (atten_le he he' hx) hq
      have hd' : u ∉ L := by rw [← List.mem_toFinset,hl]; simp
      have hh : (u :: L).toFinset = S := by rw [List.toFinset_cons,hl,insert_erase hu]
      refine ⟨u :: L, List.nodup_cons.mpr ⟨hd',hd⟩,hh,?_,?_⟩
      · rw [Rooted,hh,mul_one]
        exact ⟨lt_of_le_of_lt ha ht,hr⟩
      · rw [bound, hh,mul_one,neg_one_mul, ← sub_eq_add_neg]
        have hcard : S.card = (S.erase u).card + 1 := (card_erase_add_one hu).symm
        rw [hcard, pow_succ']
        exact mul_le_mul (sub_le_sub_left ha 1) hb (pow_nonneg (sub_nonneg.mpr ht.le) _)
          (sub_nonneg.mpr (ha.trans ht.le))
    · rw [Finset.not_nonempty_iff_eq_empty] at hn
      subst S
      exact ⟨[],by simp [Rooted,bound]⟩

/-- If the edges with t_e ≤ t < 1 span a connected graph,
|P'(z)| ≥ |V|(1-t)^(|V|-1) at every root. -/
theorem uniform_slope {V : Finset ι} {E : List (Bond ι)}
    (he : Good E) (hv : Internal V E)
    {t : ℝ} (ht : t < 1) (hc : ConnectedAt V E t)
    {z : ℂ} (hz : (poly V E).eval z = 0) :
    ((V.card : ℝ) * (1-t)^(V.card-1))^2 ≤ normSq ((derivative (poly V E)).eval z) := by
  have hm := circle he hv ((eval_poly V E z).symm.trans hz)
  have hs := sub_pos.mpr ht
  have hn (u : ι) (hu : u ∈ V) :
      0 ≤ (1-t)^(V.card-1) ∧ ((1-t)^(V.card-1)) ^ 2 ≤
        normSq (Z (V.erase u) E (fun _ => z)) := by
    obtain ⟨L,hd,hl,_,hb⟩ := cut_order he ht hc (V.erase u) (erase_ssubset hu)
    have hr : Disks L.toFinset (fun _ => z) (fun _ => 1) := by
      intro _ _
      simp [hm]
    have hi := (closed_enclosure L hd he hr).2.1
    rw [hl] at hi
    rw [card_erase_of_mem hu] at hb
    exact ⟨by positivity, le_trans (pow_le_pow_left₀ (by positivity) hb 2) hi⟩
  have hw := root_slope he hv hz (fun _ => (1-t)^(V.card-1)) hn
  rwa [sum_const,nsmul_eq_mul] at hw

theorem connected_simple {V : Finset ι} {E : List (Bond ι)} (hV : V.Nonempty)
    (he : Good E) (hv : Internal V E)
    {t : ℝ} (ht : t < 1) (hc : ConnectedAt V E t)
    {z : ℂ} (hz : (poly V E).eval z = 0) : (derivative (poly V E)).eval z ≠ 0 := by
  have hu := uniform_slope he hv ht hc hz
  have hn : 0 < V.card := card_pos.mpr hV
  have hs := sub_pos.mpr ht
  exact normSq_pos.mp (lt_of_lt_of_le (by positivity) hu)

theorem uniform_gap {V : Finset ι} {E : List (Bond ι)}
    (he : Good E) (hv : Internal V E)
    {t : ℝ} (ht : t < 1) (hc : ConnectedAt V E t) (c : ℕ)
    {z w : ℂ} (hz : (poly V E).eval z = 0)
    (hw : (poly V E).eval w = 0) (hne : w ≠ z) :
    ((V.card : ℝ) * (1-t)^(V.card-1))^2 ≤ (mass V E c)^2 * normSq (w-z) :=
  le_trans (uniform_slope he hv ht hc hz) (slope_upper he hv c hz hw hne)

end
end Ising

#check Ising.uniform_slope
#check Ising.connected_simple
#check Ising.uniform_gap
#print axioms Ising.uniform_slope
#print axioms Ising.connected_simple
#print axioms Ising.uniform_gap
