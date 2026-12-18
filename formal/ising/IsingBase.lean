import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
The normalized Ising partition function on a finite vertex set.
A spin configuration is the subset of sites carrying a minus spin.
Edges are a list, so loops and parallel interactions are allowed.
A vertex outside the active set is pinned at plus.
-/
namespace Ising
open Finset Complex
noncomputable section

structure Bond (ι : Type*) where
  u : ι
  v : ι
  t : ℝ

variable {ι : Type*} [DecidableEq ι]

def Good (E : List (Bond ι)) : Prop := ∀ e ∈ E, 0 ≤ e.t ∧ e.t ≤ 1

def Internal (V : Finset ι) (E : List (Bond ι)) : Prop :=
  ∀ e ∈ E, e.u ∈ V ∧ e.v ∈ V

def Inside (V : Finset ι) (z : ι → ℂ) : Prop := ∀ v ∈ V, normSq (z v) < 1

def Bwt (e : Bond ι) (S : Finset ι) : ℂ :=
  if e.u ∈ S ↔ e.v ∈ S then 1 else (e.t : ℂ)

def weight : List (Bond ι) → Finset ι → ℂ
  | [], _ => 1
  | e :: E, S => Bwt e S * weight E S

def term (E : List (Bond ι)) (z : ι → ℂ) (S : Finset ι) : ℂ :=
  weight E S * ∏ v ∈ S, z v

def Z (V : Finset ι) (E : List (Bond ι)) (z : ι → ℂ) : ℂ :=
  ∑ S ∈ V.powerset, term E z S

theorem Z_nil (V : Finset ι) (z : ι → ℂ) :
    Z V [] z = ∏ i ∈ V, (1+z i) := by
  simp only [Z, term, weight, one_mul, prod_one_add]

@[simp] theorem weight_empty (E : List (Bond ι)) : weight E ∅ = 1 := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [weight, Bwt, ih]

@[simp] theorem Z_empty (E : List (Bond ι)) (z : ι → ℂ) : Z ∅ E z = 1 := by
  simp [Z, term]

def amp (z : ι → ℂ) (u : ι) (s : ℂ) : ι → ℂ :=
  fun i => (if u = i then s else 1) * z i

theorem amp_inside {V : Finset ι} {z : ι → ℂ} (hz : Inside V z)
    (u : ι) {s : ℂ} (hs : normSq s ≤ 1) : Inside V (amp z u s) := by
  intro i hi
  unfold amp
  split
  · rw [normSq_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (normSq_nonneg _) hs) (hz i hi)
  · simpa using hz i hi

theorem term_amp (E : List (Bond ι)) (z : ι → ℂ) (u : ι) (s : ℂ) (S : Finset ι) :
    term E (amp z u s) S = (if u ∈ S then s else 1) * term E z S := by
  unfold term amp
  rw [prod_mul_distrib, prod_ite_eq S u (fun _ => s)]
  ring

/-- The affine function of the multiplier at a single site. -/
theorem slice (V : Finset ι) (E : List (Bond ι)) (z : ι → ℂ) (u : ι) :
    ∃ A B : ℂ, ∀ s : ℂ, Z V E (amp z u s) = A + s*B := by
  refine ⟨∑ S ∈ V.powerset, if u ∈ S then 0 else term E z S,
          ∑ S ∈ V.powerset, if u ∈ S then term E z S else 0, ?_⟩
  intro s
  unfold Z
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [term_amp]
  by_cases h : u ∈ S <;> simp [h]

def flip (z : ι → ℂ) (u : ι) := amp z u (-1)

theorem flip_inside {V : Finset ι} {z : ι → ℂ} (hz : Inside V z) (u : ι) :
    Inside V (flip z u) := by
  exact amp_inside hz u (by simp)

theorem edge_identity (V : Finset ι) (E : List (Bond ι)) (z : ι → ℂ) (e : Bond ι) :
    2 * Z V (e :: E) z = ((1+e.t : ℝ) : ℂ) * Z V E z +
      ((1-e.t : ℝ) : ℂ) * Z V E (flip (flip z e.u) e.v) := by
  unfold Z flip
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [term_amp, term_amp]
  by_cases hu : e.u ∈ S <;> by_cases hv : e.v ∈ S <;>
    simp [term, weight, Bwt, hu, hv] <;> ring

end
end Ising
