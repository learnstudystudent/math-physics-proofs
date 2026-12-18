import IsingThreeCore

/-!
An exact distance law for an arbitrary finite list of bonds on three labelled sites.
Loops have no effect. Each pair of sites has a single effective parameter.
-/
namespace Ising.Three
open Finset Complex Polynomial
open Ising.Example (V)
noncomputable section

def between (i j : ℕ) (e : Bond ℕ) :=
  (e.u=i ∧ e.v=j) ∨ (e.u=j ∧ e.v=i)
instance (i j : ℕ) (e : Bond ℕ) : Decidable (between i j e) := by
  unfold between
  infer_instance

def pair (i j : ℕ) : List (Bond ℕ) → ℝ
  | [] => 1
  | e :: E => if between i j e then e.t * pair i j E else pair i j E

theorem pair_good (i j : ℕ) {E : List (Bond ℕ)} (he : Good E) :
    0 ≤ pair i j E ∧ pair i j E ≤ 1 := by
  induction E with
  | nil => simp [pair]
  | cons e E ih =>
    have ht := he e (by simp)
    have hp := ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
    rw [pair]
    split
    · exact ⟨mul_nonneg ht.1 hp.1, (mul_le_of_le_one_left hp.1 ht.2).trans hp.2⟩
    exact hp

theorem pair_le {i j : ℕ} {E : List (Bond ℕ)} (he : Good E)
    {e : Bond ℕ} (hh : e ∈ E) (hp : between i j e) : pair i j E ≤ e.t := by
  induction E with
  | nil => simp at hh
  | cons b E ih =>
    have he' : Good E := fun f hf => he f (List.mem_cons_of_mem _ hf)
    have ht := he b (by simp)
    have hw := pair_good i j he'
    rw [pair]
    rcases List.mem_cons.mp hh with rfl | hm
    · rw [ite_eq_left hp]
      exact mul_le_of_le_one_right ht.1 hw.2
    split
    · exact (mul_le_of_le_one_left hw.1 ht.2).trans (ih he' hm)
    exact ih he' hm

def sumW (a b c : ℝ) := a*b + b*c + c*a
def sigma (E : List (Bond ℕ)) : ℝ := sumW (pair 0 1 E) (pair 1 2 E) (pair 2 0 E)

theorem singles {E : List (Bond ℕ)} (hv : Internal V E) :
    weight E {0} = (pair 2 0 E : ℂ) * pair 0 1 E ∧
    weight E {1} = (pair 0 1 E : ℂ) * pair 1 2 E ∧
    weight E {2} = (pair 1 2 E : ℂ) * pair 2 0 E := by
  induction E with
  | nil => simp [pair,weight]
  | cons e E ih =>
    have hv' : Internal V E := fun f hf => hv f (List.mem_cons_of_mem _ hf)
    obtain ⟨ha,hb,hc⟩ := ih hv'
    have h := hv e (by simp)
    simp [V] at h
    simp only [weight,ha,hb,hc,pair]
    rcases h.1 with h0 | h0 | h0 <;> rcases h.2 with h1 | h1 | h1 <;>
      norm_num [Bwt,between,h0,h1] <;> constructor <;> ring1

theorem polynomial {E : List (Bond ℕ)} (hv : Internal V E) (z : ℂ) :
    (poly V E).eval z = P (sigma E) z := by
  obtain ⟨ha,hb,hc⟩ := singles hv
  have hab : weight E {0,1} = weight E {2} := by
    rw [← show V \ {2} = {0,1} by decide,cut_complement E hv]
  have hbc : weight E {1,2} = weight E {0} := by
    rw [← show V \ {0} = {1,2} by decide,cut_complement E hv]
  have hac : weight E {0,2} = weight E {1} := by
    rw [← show V \ {1} = {0,2} by decide,cut_complement E hv]
  have he : weight E V = 1 := by simpa using cut_complement E hv ∅
  have hp : V.powerset = {∅,{0},{1},{2},{0,1},{0,2},{1,2},V} := by decide
  unfold poly
  rw [hp]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton,hab,hbc,hac,ha,hb,hc,he]
  norm_num [V,eval_finsetSum,P,sigma,sumW]
  ring

def distances (E : List (Bond ℕ)) : Set ℝ :=
  {d | ∃ z w : ℂ, (poly V E).eval z = 0 ∧ (poly V E).eval w = 0 ∧
       z ≠ w ∧ normSq (z-w) = d}

theorem distances_eq {E : List (Bond ℕ)} (hv : Internal V E) :
    distances E = spectrum (sigma E) := by
  unfold distances spectrum
  simp only [polynomial hv]

theorem sigma_nonneg {E : List (Bond ℕ)} (he : Good E) : 0 ≤ sigma E := by
  have ha := (pair_good 0 1 he).1
  have hb := (pair_good 1 2 he).1
  have hc := (pair_good 2 0 he).1
  unfold sigma sumW
  positivity

theorem exact_distances {E : List (Bond ℕ)} (he : Good E) (hv : Internal V E)
    (hs : sigma E < 3) :
    distances E = {3-sigma E, (3-sigma E)*(1+sigma E)} := by
  rw [distances_eq hv,spectrum_eq (sigma_nonneg he) hs]

theorem exact_minimum {E : List (Bond ℕ)} (he : Good E) (hv : Internal V E)
    (hs : sigma E < 3) :
    IsLeast (distances E) (3-sigma E) := by
  rw [distances_eq hv]
  exact nearest (sigma_nonneg he) hs

theorem equal_case :
    IsLeast (distances Example.E) ((3/2:ℝ)^2) := by
  have h : sigma Example.E = 3/4 := by
    norm_num [sigma,sumW,Example.E,pair,between]
  have ht := exact_minimum Example.good Example.internal (by rw [h]; norm_num)
  rw [h,show (3:ℝ)-3/4=(3/2)^2 by norm_num] at ht
  exact ht

end
end Ising.Three

#print Ising.Three.distances
#print Ising.Three.sigma
#check Ising.Three.exact_distances
#check Ising.Three.exact_minimum
#check Ising.Three.equal_case
#print axioms Ising.Three.polynomial
#print axioms Ising.Three.exact_distances
#print axioms Ising.Three.exact_minimum
#print axioms Ising.Three.equal_case
