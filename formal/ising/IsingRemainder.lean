import IsingDerivative

/-! Centered second-order remainder on the unit circle.
The integer center can be selected after the bound is proved. -/
namespace Ising
open Finset Complex
noncomputable section

theorem plus_energy {x y : ℂ} {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ H)
    (hx : normSq x ≤ a^2*H) (hy : normSq y ≤ b^2*H) :
    normSq (x+y) ≤ (a+b)^2*H := by
  have hd : dot x y ^ 2 ≤ normSq x * normSq y := by
    have ht : dot x y ^ 2 + (x.re*y.im - x.im*y.re)^2 = normSq x * normSq y := by
      simp only [dot,normSq_apply]
      ring
    linarith [sq_nonneg (x.re*y.im - x.im*y.re)]
  have hp : dot x y ≤ a*b*H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [show (a*b*H)^2 = a^2*H*(b^2*H) by ring]
    exact le_trans hd (mul_le_mul hx hy (normSq_nonneg _) (by positivity))
  have he : normSq (x+y) = normSq x + normSq y + 2*dot x y := by
    simp only [normSq_apply,add_re,add_im,dot]
    ring
  linarith

theorem sum_energy {ι : Type*} (V : Finset ι) (x : ι → ℂ) (a : ι → ℝ)
    {H : ℝ} (hh : 0 ≤ H)
    (h : ∀ i ∈ V, 0 ≤ a i ∧ normSq (x i) ≤ (a i)^2*H) :
    normSq (∑ i ∈ V, x i) ≤ (∑ i ∈ V, a i)^2*H := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert u V hu ih =>
    have ht := h u (mem_insert_self _ _)
    have hr := fun i (hi : i ∈ V) => h i (mem_insert_of_mem hi)
    rw [sum_insert hu,sum_insert hu]
    exact plus_energy ht.1 (sum_nonneg (fun i hi => (hr i hi).1)) hh ht.2 (ih hr)

def cost (k c : ℕ) : ℝ := ((k:ℝ)-c)*(k-c-1)/2

def defect (k c : ℕ) (x : ℂ) : ℂ :=
  x^k - x^c - ((k:ℂ)-c)*(x-1)*x^c

theorem cost_nonneg (k c : ℕ) : 0 ≤ cost k c := by
  unfold cost
  rcases le_or_gt k c with h | h
  · have hs : (k:ℝ) ≤ c := by exact_mod_cast h
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by norm_num)
  · have hs : (c:ℝ)+1 ≤ k := by exact_mod_cast h
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)

theorem energy_right {x : ℂ} (hx : normSq x = 1) (k : ℕ) :
    normSq (defect k 0 x) ≤ (cost k 0)^2 * normSq (x-1)^2 := by
  induction k with
  | zero => simp [defect,cost]
  | succ k ih =>
    have he : defect (k+1) 0 x = x*defect k 0 x + (k:ℂ)*(x-1)^2 := by
      simp only [defect,Nat.cast_succ,Nat.cast_zero,pow_zero,pow_succ]
      ring
    have hc : cost (k+1) 0 = cost k 0 + k := by
      simp only [cost,Nat.cast_succ,Nat.cast_zero]
      ring
    rw [he,hc]
    apply plus_energy (cost_nonneg _ _) (by positivity) (sq_nonneg _)
    · rwa [normSq_mul,hx,one_mul]
    · rw [normSq_mul, normSq_natCast, map_pow, pow_two (k:ℝ)]

theorem energy_left {x : ℂ} (hx : normSq x = 1) (c : ℕ) :
    normSq (defect 0 c x) ≤ (cost 0 c)^2 * normSq (x-1)^2 := by
  induction c with
  | zero => exact energy_right hx 0
  | succ c ih =>
    have he : defect 0 (c+1) x = defect 0 c x + ((c+1:ℕ):ℂ)*(x-1)^2*x^c := by
      simp only [defect,Nat.cast_succ,Nat.cast_zero,pow_zero,pow_succ]
      ring
    have hc : cost 0 (c+1) = cost 0 c + ((c+1:ℕ):ℝ) := by
      simp only [cost,Nat.cast_succ,Nat.cast_zero]
      ring
    rw [he,hc]
    apply plus_energy (cost_nonneg _ _) (by positivity) (sq_nonneg _) ih
    rw [normSq_mul, map_pow, hx, one_pow, mul_one, normSq_mul, normSq_natCast, map_pow,
        pow_two ((c+1:ℕ):ℝ)]

theorem centered_energy {x : ℂ} (hx : normSq x = 1) (k c : ℕ) :
    normSq (defect k c x) ≤ (cost k c)^2 * normSq (x-1)^2 := by
  induction k generalizing c with
  | zero => exact energy_left hx c
  | succ k ih =>
    cases c with
    | zero => exact energy_right hx (k+1)
    | succ c =>
      have he : defect (k+1) (c+1) x = x*defect k c x := by
        simp only [defect,Nat.cast_succ,pow_succ]
        ring
      have hc : cost (k+1) (c+1) = cost k c := by
        simp only [cost,Nat.cast_succ]
        ring
      rw [he,hc,normSq_mul,hx,one_mul]
      exact ih c

end
end Ising

#print axioms Ising.centered_energy
