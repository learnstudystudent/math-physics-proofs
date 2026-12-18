import IsingAngle
import Mathlib.Algebra.Polynomial.Derivative

/-! The formal derivative of the univariate partition polynomial, its
decomposition into pinned contributions, and quantitative non-cancellation. -/
namespace Ising
open Finset Complex Polynomial
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def poly (V : Finset ι) (E : List (Bond ι)) : ℂ[X] :=
  ∑ S ∈ V.powerset, C (weight E S) * X ^ S.card

theorem eval_poly (V : Finset ι) (E : List (Bond ι)) (z : ℂ) :
    (poly V E).eval z = Z V E (fun _ => z) := by
  simp [poly, Z, term, eval_finsetSum]

theorem sum_erase (V : Finset ι) (E : List (Bond ι)) (z : ℂ) :
    (∑ u ∈ V, (Z V E (fun _ => z) - Z (V.erase u) E (fun _ => z))) =
      ∑ S ∈ V.powerset, (S.card : ℂ) * term E (fun _ => z) S := by
  have local_id (u : ι) :
      Z V E (fun _ => z) - Z (V.erase u) E (fun _ => z) =
        ∑ S ∈ V.powerset, if u ∈ S then term E (fun _ => z) S else 0 := by
    rw [← pin V E (fun _ => z) u]
    unfold Z
    rw [← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    rw [term_amp]
    by_cases h : u ∈ S <;> simp [h]
  simp_rw [local_id]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro S hS
  have he : V.filter (fun i => i ∈ S) = S := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun hi => ⟨(mem_powerset.mp hS) hi,hi⟩⟩
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]

theorem euler (V : Finset ι) (E : List (Bond ι)) (z : ℂ) :
    z * (derivative (poly V E)).eval z =
    ∑ u ∈ V, (Z V E (fun _ => z) - Z (V.erase u) E (fun _ => z)) := by
  rw [sum_erase]
  unfold poly
  rw [map_sum, eval_finsetSum, Finset.mul_sum]
  apply sum_congr rfl
  intro S _
  rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  unfold term
  rw [prod_const]
  cases S.card with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

omit [DecidableEq ι] in
theorem dot_sum (V : Finset ι) (g : ι → ℂ) (x : ℂ) :
    dot (∑ u ∈ V, g u) x = ∑ u ∈ V, dot (g u) x := by
  classical
  induction V using Finset.induction_on with
  | empty => simp [dot]
  | @insert a V ha ih => rw [sum_insert ha, sum_insert ha, dot_add, ih]

omit [DecidableEq ι] in
theorem no_cancellation (V : Finset ι) (g : ι → ℂ) (lb : ι → ℝ)
    (hn : ∀ i ∈ V, 0 ≤ lb i ∧ (lb i)^2 ≤ normSq (g i))
    (ha : ∀ i ∈ V, ∀ j ∈ V,
      0 ≤ dot (g i) (g j) ∧ dot (g i) (g j) ^ 2 = normSq (g i)*normSq (g j)) :
    (∑ u ∈ V, lb u)^2 ≤ normSq (∑ u ∈ V, g u) := by
  have hd (x : ℂ) : normSq x = dot x x := by rw [normSq_apply]; rfl
  rw [hd, dot_sum, pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [dot_symm, dot_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨h₁,h₂⟩ := ha j hj i hi
  apply le_of_sq_le_sq _ h₁
  rw [mul_pow, h₂,mul_comm (normSq _)]
  exact mul_le_mul (hn i hi).2 (hn j hj).2 (sq_nonneg _) (normSq_nonneg _)

/-- Any collection of certified lower bounds on the pinned partition functions
gives an additive lower bound on the modulus of the formal derivative at a root. -/
theorem root_slope {V : Finset ι} {E : List (Bond ι)} (hE : Good E) (hv : Internal V E)
    {z : ℂ} (h : (poly V E).eval z = 0) (lb : ι → ℝ)
    (hn : ∀ i ∈ V, 0 ≤ lb i ∧ (lb i)^2 ≤ normSq (Z (V.erase i) E (fun _ => z))) :
    (∑ i ∈ V, lb i)^2 ≤ normSq ((derivative (poly V E)).eval z) := by
  rw [eval_poly] at h
  have hc := circle hE hv h
  have hz : Closed V (fun _ => z) := fun _ _ => hc.le
  have he := euler V E z
  simp only [h,zero_sub,Finset.sum_neg_distrib] at he
  have eq := congrArg normSq he
  rw [normSq_mul,hc,one_mul,normSq_neg] at eq
  rw [eq]
  exact no_cancellation V (fun i => Z (V.erase i) E (fun _ => z)) lb hn
    (fun i _ _ hj => align hE hz h i hj)

/-- Orders for each pinned root can be selected independently of the unknown zero. -/
theorem derivative_bound {V : Finset ι} {E : List (Bond ι)}
    (hE : Good E) (hv : Internal V E) (orders : ι → List ι)
    (ho : ∀ i ∈ V, (orders i).Nodup ∧ (orders i).toFinset = V.erase i)
    {z : ℂ} (h : (poly V E).eval z = 0) :
    (∑ i ∈ V, bound E (fun _ => 1) (-1) (orders i))^2 ≤
      normSq ((derivative (poly V E)).eval z) := by
  have hc := circle hE hv ((eval_poly V E z).symm.trans h)
  apply root_slope hE hv h
  intro i hi
  obtain ⟨hd,hf⟩ := ho i hi
  have hr : Disks (orders i).toFinset (fun _ => z) (fun _ => 1) := by
    intro _ _
    simp [hc]
  have hh := closed_enclosure (orders i) hd hE hr
  rw [hf] at hh
  exact ⟨hh.1,hh.2.1⟩

/-- A rooted elimination order for each pinned graph certifies simplicity. -/
theorem simple {V : Finset ι} {E : List (Bond ι)} (hV : V.Nonempty)
    (hE : Good E) (hv : Internal V E) (orders : ι → List ι)
    (ho : ∀ i ∈ V, (orders i).Nodup ∧ (orders i).toFinset = V.erase i)
    (hp : ∀ i ∈ V, Rooted E (fun _ => 1) (orders i))
    {z : ℂ} (h : (poly V E).eval z = 0) : (derivative (poly V E)).eval z ≠ 0 := by
  have hs : 0 < ∑ i ∈ V, bound E (fun _ => 1) (-1) (orders i) :=
    Finset.sum_pos (fun i hi => rooted_pos (hp i hi)) hV
  exact normSq_pos.mp (lt_of_lt_of_le (pow_pos hs 2) (derivative_bound hE hv orders ho h))

end
end Ising

#print Ising.poly
#check Ising.euler
#check Ising.derivative_bound
#check Ising.simple
#print axioms Ising.euler
#print axioms Ising.root_slope
#print axioms Ising.derivative_bound
#print axioms Ising.simple
