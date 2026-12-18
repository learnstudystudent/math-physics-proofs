import IsingConnect

/-! Reflection of the spin count and the optimal choice of integer centre. -/
namespace Ising
open Finset Complex Polynomial
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def totalW (V : Finset ι) (E : List (Bond ι)) : ℝ :=
  ∑ S ∈ V.powerset, realWeight E S

def costPair (N c : ℕ) := cost 0 c + cost N c

theorem total_nonneg (V : Finset ι) {E : List (Bond ι)} (he : Good E) : 0 ≤ totalW V E :=
  sum_nonneg fun S _ => weight_pos E he S

theorem total_is_Z (V : Finset ι) (E : List (Bond ι)) :
    Z V E (fun _ => 1) = (totalW V E : ℂ) := by
  simp [Z,term,real_weight,totalW]
  generalize V.powerset = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert S T hs ih => rw [sum_insert hs, sum_insert hs, ofReal_add, ih]

theorem real_complement {V : Finset ι} {E : List (Bond ι)} (hv : Internal V E)
    (S : Finset ι) : realWeight E (V \ S) = realWeight E S := by
  have h := cut_complement E hv S
  rw [real_weight,real_weight] at h
  exact ofReal_injective h

theorem mass_symm {V : Finset ι} {E : List (Bond ι)} (hv : Internal V E) (c : ℕ) :
    2*mass V E c =
      ∑ S ∈ V.powerset, realWeight E S * (cost S.card c + cost (V.card-S.card) c) := by
  have h : mass V E c = ∑ S ∈ V.powerset, realWeight E S * cost (V.card-S.card) c := by
    unfold mass
    refine Finset.sum_bij' (fun S _ => V \ S) (fun S _ => V \ S)
      (fun S _ => mem_powerset.mpr sdiff_subset)
      (fun S _ => mem_powerset.mpr sdiff_subset) ?_ ?_ ?_
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
    · intro S hS
      have ht := mem_powerset.mp hS
      rw [real_complement hv,card_sdiff_of_subset ht,Nat.sub_sub_self (card_le_card ht)]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← h,two_mul]
  rfl

theorem mass_difference {V : Finset ι} {E : List (Bond ι)} (hv : Internal V E)
    (c r : ℕ) :
    2*(mass V E r - mass V E c) =
    ((r:ℝ)-c)*((r:ℝ)+c+1-V.card)*totalW V E := by
  rw [mul_sub,mass_symm hv,mass_symm hv,← Finset.sum_sub_distrib]
  unfold totalW
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro S hS
  unfold cost
  rw [Nat.cast_sub (card_le_card (mem_powerset.mp hS))]
  ring

theorem optimal_center {V : Finset ι} {E : List (Bond ι)}
    (he : Good E) (hv : Internal V E) (r : ℕ) :
    mass V E ((V.card-1)/2) ≤ mass V E r := by
  let c := (V.card-1)/2
  have h := mass_difference hv c r
  have ht := total_nonneg V he
  have hp : 0 ≤ ((r:ℝ)-c)*((r:ℝ)+c+1-V.card) := by
    rcases lt_trichotomy r c with hl | heq | hg
    · have hr : (r:ℝ) ≤ c := by exact_mod_cast hl.le
      have had : (r:ℝ)+c+1 ≤ V.card := by
        exact_mod_cast (show r+c+1 ≤ V.card by unfold c at *; omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rw [heq,sub_self,zero_mul]
    · have hr : (c:ℝ) ≤ r := by exact_mod_cast hg.le
      have had : (V.card:ℝ) ≤ (r:ℝ)+c+1 := by
        exact_mod_cast (show V.card ≤ r+c+1 by unfold c at *; omega)
      exact mul_nonneg (by linarith) (by linarith)
  change mass V E c ≤ mass V E r
  linarith only [h,mul_nonneg hp ht]

theorem pair_id (k N c : ℕ) (hk : k ≤ N) :
    cost k c + cost (N-k) c = costPair N c - k*((N:ℝ)-k) := by
  unfold costPair cost
  rw [Nat.cast_sub hk,Nat.cast_zero]
  ring

theorem pair_central (N : ℕ) :
    costPair N ((N-1)/2) = (↑(N/2 : ℕ) : ℝ) * ((N:ℝ)-↑(N/2 : ℕ)) := by
  unfold costPair cost
  rw [Nat.cast_zero]
  let c := (N-1)/2
  let a := N/2
  change ((0:ℝ)-c)*(0-c-1)/2+((N:ℝ)-c)*(N-c-1)/2 = (a:ℝ)*((N:ℝ)-a)
  rcases (show (N=0 ∧ a=0 ∧ c=0) ∨ (N=2*a ∧ c+1=a) ∨ (N=2*a+1 ∧ c=a) by
     unfold a c; omega) with ⟨h,h',h''⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [h,h',h'']
    norm_num
  · have hn : (N:ℝ) = 2*a := by exact_mod_cast h
    have hc : (c:ℝ)+1 = a := by exact_mod_cast h'
    rw [hn,← hc]
    ring
  · have hn : (N:ℝ) = 2*a+1 := by exact_mod_cast h
    rw [hn,h']
    ring

end
end Ising

#check Ising.mass_difference
#check Ising.optimal_center
#print axioms Ising.mass_difference
#print axioms Ising.optimal_center
#print axioms Ising.pair_central
