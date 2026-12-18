import IsingRemainder

/-!
Root-separation certificates for the normalized Ising polynomial.
No roots need to be approximated in order to evaluate the two sides'
graph-dependent constants.
-/
namespace Ising
open Finset Complex Polynomial
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def realWeight : List (Bond ι) → Finset ι → ℝ
  | [], _ => 1
  | e :: E, S => (if e.u ∈ S ↔ e.v ∈ S then 1 else e.t) * realWeight E S

theorem real_weight (E : List (Bond ι)) (S : Finset ι) :
    weight E S = ↑(realWeight E S) := by
  induction E with
  | nil => simp [weight,realWeight]
  | cons e E ih =>
    rw [weight,realWeight,ofReal_mul,ih]
    unfold Bwt
    split <;> simp

theorem weight_pos (E : List (Bond ι)) (hE : Good E) (S : Finset ι) :
    0 ≤ realWeight E S := by
  induction E with
  | nil => simp [realWeight]
  | cons e E ih =>
    rw [realWeight]
    exact mul_nonneg (by split; exact zero_le_one; exact (hE e (by simp)).1)
      (ih (fun f hf => hE f (List.mem_cons_of_mem _ hf)))

def mass (V : Finset ι) (E : List (Bond ι)) (c : ℕ) : ℝ :=
  ∑ S ∈ V.powerset, realWeight E S * cost S.card c

def slopeCert (V : Finset ι) (E : List (Bond ι)) (orders : ι → List ι) : ℝ :=
  ∑ i ∈ V, bound E (fun _ => 1) (-1) (orders i)

theorem defect_sum (V : Finset ι) (E : List (Bond ι)) (c : ℕ) (z x : ℂ) :
    (∑ S ∈ V.powerset, term E (fun _ => z) S * defect S.card c x) =
      (poly V E).eval (z*x) - x^c*(poly V E).eval z -
      (x-1)*x^c*(z*(derivative (poly V E)).eval z - (c:ℂ)*(poly V E).eval z) := by
  rw [euler, sum_erase,eval_poly,eval_poly]
  unfold Z
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp only [term,prod_const,mul_pow,defect]
  ring

theorem defect_bound {V : Finset ι} {E : List (Bond ι)} (hE : Good E) (c : ℕ)
    {z x : ℂ} (hz : normSq z = 1) (hx : normSq x = 1) :
    normSq (∑ S ∈ V.powerset, term E (fun _ => z) S * defect S.card c x) ≤
      (mass V E c)^2 * normSq (x-1)^2 := by
  apply sum_energy _ _ (fun S => realWeight E S * cost S.card c) (sq_nonneg _)
  intro S _
  refine ⟨mul_nonneg (weight_pos E hE S) (cost_nonneg _ _), ?_⟩
  unfold term
  rw [prod_const, normSq_mul, normSq_mul, map_pow, hz, one_pow, mul_one,
      real_weight, normSq_ofReal, ← pow_two, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (centered_energy hx _ _) (sq_nonneg _)

/-- A two-root upper bound for the formal derivative, with an arbitrary center. -/
theorem slope_upper {V : Finset ι} {E : List (Bond ι)}
    (hE : Good E) (hv : Internal V E) (c : ℕ)
    {z w : ℂ} (hz : (poly V E).eval z = 0) (hw : (poly V E).eval w = 0)
    (hne : w ≠ z) :
    normSq ((derivative (poly V E)).eval z) ≤ (mass V E c)^2 * normSq (w-z) := by
  have hz' := circle hE hv ((eval_poly V E z).symm.trans hz)
  have hw' := circle hE hv ((eval_poly V E w).symm.trans hw)
  have hn := normSq_pos.mp (show 0 < normSq z by rw [hz']; exact zero_lt_one)
  let x := w/z
  have hx : normSq x = 1 := by rw [show x = w/z by rfl, normSq_div, hw', hz', div_one]
  have he : z*x = w := mul_div_cancel₀ _ hn
  have hd : normSq (w-z) = normSq (x-1) := by
    rw [show w-z = z*(x-1) by rw [mul_sub,he,mul_one],normSq_mul,hz',one_mul]
  have hp : 0 < normSq (x-1) := by rw [← hd]; exact normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hb := defect_bound (V:=V) hE c hz' hx
  rw [defect_sum, he, hz, hw, mul_zero, mul_zero, sub_zero, sub_zero, zero_sub,
      normSq_neg, normSq_mul, normSq_mul, map_pow, hx, one_pow, mul_one, normSq_mul,
      hz', one_mul] at hb
  rw [hd]
  apply le_of_mul_le_mul_left _ hp
  convert hb using 1
  ring

/-- Quantitative separation, expressed without division. All weights are
explicit. The right hand side can be zero only if the slope certificate is zero. -/
theorem separation {V : Finset ι} {E : List (Bond ι)}
    (hE : Good E) (hv : Internal V E) (orders : ι → List ι)
    (ho : ∀ i ∈ V, (orders i).Nodup ∧ (orders i).toFinset = V.erase i)
    (c : ℕ) {z w : ℂ} (hz : (poly V E).eval z = 0)
    (hw : (poly V E).eval w = 0) (hne : w ≠ z) :
    (slopeCert V E orders)^2 ≤ (mass V E c)^2 * normSq (w-z) :=
  le_trans (derivative_bound hE hv orders ho hz) (slope_upper hE hv c hz hw hne)

theorem separation_ratio {V : Finset ι} {E : List (Bond ι)} (hV : V.Nonempty)
    (hE : Good E) (hv : Internal V E) (orders : ι → List ι)
    (ho : ∀ i ∈ V, (orders i).Nodup ∧ (orders i).toFinset = V.erase i)
    (hp : ∀ i ∈ V, Rooted E (fun _ => 1) (orders i))
    (c : ℕ) {z w : ℂ} (hz : (poly V E).eval z = 0)
    (hw : (poly V E).eval w = 0) (hne : w ≠ z) :
    0 < mass V E c ∧ 0 < slopeCert V E orders ∧
      (slopeCert V E orders / mass V E c)^2 ≤ normSq (w-z) := by
  have hs : 0 < slopeCert V E orders :=
    Finset.sum_pos (fun i hi => rooted_pos (hp i hi)) hV
  have he := separation hE hv orders ho c hz hw hne
  have hm : 0 ≤ mass V E c :=
    Finset.sum_nonneg (fun S _ => mul_nonneg (weight_pos E hE S) (cost_nonneg _ _))
  have hm' : 0 < mass V E c := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
      exact False.elim ((not_lt_of_ge he) (pow_pos hs 2))
    · exact h
  refine ⟨hm',hs,?_⟩
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hm' 2)).mpr (by rw [mul_comm]; exact he)

end
end Ising

#print Ising.cost
#print Ising.mass
#print Ising.slopeCert
#check Ising.separation
#check Ising.separation_ratio
#print axioms Ising.slope_upper
#print axioms Ising.separation
#print axioms Ising.separation_ratio
