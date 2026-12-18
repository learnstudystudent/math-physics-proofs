import IsingMass
import IsingThreeEnd

/-! A separation certificate depending only on the vertex count and a connectivity threshold. -/
namespace Ising
open Finset Complex Polynomial
noncomputable section
variable {ι : Type*} [DecidableEq ι]

theorem upper_bound_order {V : Finset ι} {E : List (Bond ι)} (he : Good E)
    {t : ℝ} (ht : 0 ≤ t) (hc : ConnectedAt V E t) (S : Finset ι) (hs : S ⊂ V) :
    ∃ L : List ι, L.Nodup ∧ L.toFinset = S ∧ 0 ≤ bound E (fun _ => 1) 1 L ∧
      bound E (fun _ => 1) 1 L ≤ (1+t)^S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨u,hu,e,he',hx,hq⟩ := hc S hs hn
      have hlt := erase_ssubset hu
      obtain ⟨L,hd,hl,hr,hb⟩ := ih _ hlt (lt_trans hlt hs)
      have ha := le_trans (atten_le he he' hx) hq
      have h0 := (strip_good S u E he).2.1
      have hd' : u ∉ L := by rw [← List.mem_toFinset,hl]; simp
      have hh : (u :: L).toFinset = S := by rw [List.toFinset_cons,hl,insert_erase hu]
      refine ⟨u :: L, List.nodup_cons.mpr ⟨hd',hd⟩,hh,?_⟩
      rw [bound, hh,mul_one,one_mul]
      have hcard : S.card = (S.erase u).card + 1 := (card_erase_add_one hu).symm
      rw [hcard, pow_succ']
      exact ⟨mul_nonneg (by linarith) hr, mul_le_mul (by linarith) hb hr (by linarith)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hn
      subst S
      exact ⟨[],by simp [bound]⟩

theorem tree_total {V : Finset ι} {E : List (Bond ι)} (he : Good E)
    (hV : V.Nonempty) {t : ℝ} (ht : 0 ≤ t) (hc : ConnectedAt V E t) :
    totalW V E ≤ 2*(1+t)^(V.card-1) := by
  obtain ⟨u,hu⟩ := hV
  obtain ⟨L,hd,hl,hn,hb⟩ := upper_bound_order he ht hc (V.erase u) (erase_ssubset hu)
  have hd' : u ∉ L := by rw [← List.mem_toFinset,hl]; simp
  have hh : (u :: L).toFinset = V := by rw [List.toFinset_cons,hl,insert_erase hu]
  have hr : Disks (u :: L).toFinset (fun _ => 1) (fun _ => 1) := by intro i hi; simp
  have hz := (closed_enclosure (u :: L) (List.nodup_cons.mpr ⟨hd',hd⟩) he hr).2.2
  rw [bound,hh,one_mul,mul_one,total_is_Z,normSq_ofReal,← pow_two] at hz
  have ha := (strip_good V u E he).2
  rw [card_erase_of_mem hu] at hb
  have hmul := mul_le_mul (by linarith [ha.2] : 1+atten V u E ≤ 2) hb hn (by norm_num)
  exact (le_of_sq_le_sq hz (mul_nonneg (by linarith [ha.1]) hn)).trans hmul

/-- The product of the two integer halves of N, that is, floor(N^2 / 4). -/
def block (N : ℕ) : ℝ := (↑(N/2 : ℕ) : ℝ) * ((N:ℝ)-↑(N/2 : ℕ))

theorem block_pos (N : ℕ) (hn : 2 ≤ N) : 0 < block N := by
  have ha : 0 < (↑(N/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N/2 by omega)
  have hb : (↑(N/2 : ℕ) : ℝ) < N := by exact_mod_cast (show N/2 < N by omega)
  exact mul_pos ha (sub_pos.mpr hb)

theorem mass_nonneg (V : Finset ι) {E : List (Bond ι)} (he : Good E) (c : ℕ) :
    0 ≤ mass V E c :=
  sum_nonneg fun S _ => mul_nonneg (weight_pos E he S) (cost_nonneg _ _)

theorem central_mass {V : Finset ι} {E : List (Bond ι)}
    (he : Good E) (hv : Internal V E) :
    2*mass V E ((V.card-1)/2) ≤ block V.card * totalW V E := by
  rw [mass_symm hv,mul_comm (block V.card)]
  unfold totalW
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro S hS
  apply mul_le_mul_of_nonneg_left _ (weight_pos E he S)
  have h := card_le_card (mem_powerset.mp hS)
  rw [pair_id _ _ _ h,pair_central]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr h)))

theorem fast_mass {V : Finset ι} {E : List (Bond ι)}
    (he : Good E) (hv : Internal V E) (hn : 2 ≤ V.card)
    {t : ℝ} (ht : 0 ≤ t) (hc : ConnectedAt V E t) :
    mass V E ((V.card-1)/2) ≤ block V.card*(1+t)^(V.card-1) := by
  have hp := block_pos _ hn
  have hb := tree_total he (card_pos.mp (by omega : 0 < V.card)) ht hc
  linarith only [central_mass he hv,mul_le_mul_of_nonneg_left hb hp.le]

/-- With no spin enumeration, the chord gap is at least
N / floor(N^2/4) times ((1-t)/(1+t))^(N-1). -/
theorem fast_gap {V : Finset ι} {E : List (Bond ι)}
    (he : Good E) (hv : Internal V E) (hn : 2 ≤ V.card)
    {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) (hc : ConnectedAt V E t)
    {z w : ℂ} (hz : (poly V E).eval z = 0)
    (hw : (poly V E).eval w = 0) (hne : w ≠ z) :
    ((V.card:ℝ)*(1-t)^(V.card-1) / (block V.card*(1+t)^(V.card-1)))^2 ≤ normSq (w-z) := by
  have hp := block_pos _ hn
  have hm := fast_mass he hv hn ht hc
  have h := uniform_gap he hv hu hc ((V.card-1)/2) hz hw hne
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mass_nonneg V he _) hm 2) (normSq_nonneg _))
  rw [div_pow]
  exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm (normSq _)]; exact h')

end
end Ising

#print Ising.block
#check Ising.tree_total
#check Ising.fast_gap
#print axioms Ising.tree_total
#print axioms Ising.central_mass
#print axioms Ising.fast_mass
#print axioms Ising.fast_gap
