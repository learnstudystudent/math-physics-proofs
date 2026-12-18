import IsingConnect

/-! A triangle with t=1/2 on each edge. A sharp two-site check, and a
double root at the decoupled limit. All examples use the spin sum. -/
namespace Ising.Example
open Finset Complex Polynomial
noncomputable section

def V : Finset ℕ := {0,1,2}
def E : List (Bond ℕ) := [⟨0,1,1/2⟩,⟨1,2,1/2⟩,⟨2,0,1/2⟩]
def order (i : ℕ) : List ℕ := if i=0 then [1,2] else if i=1 then [2,0] else [0,1]

theorem good : Good E := by
  intro e he
  simp only [E,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;> norm_num

theorem internal : Internal V E := by
  intro e he
  simp only [E,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [V]

theorem orders (i : ℕ) (hi : i ∈ V) :
    (order i).Nodup ∧ (order i).toFinset = V.erase i := by
  simp [V] at hi
  rcases hi with rfl | rfl | rfl <;> decide

theorem triangle_cert : slopeCert V E order = 9/8 := by
  norm_num [slopeCert,V,E,order,bound,atten]

theorem triangle_mass : mass V E 1 = 2 := by
  have hp : V.powerset = {∅,{0},{1},{2},{0,1},{0,2},{1,2},V} := by decide
  unfold mass
  rw [hp]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  norm_num [V,realWeight,E,cost]

theorem triangle_poly (z : ℂ) :
    (poly V E).eval z = (z+1)*(z^2-z/4+1) := by
  have hp : V.powerset = {∅,{0},{1},{2},{0,1},{0,2},{1,2},V} := by decide
  unfold poly
  rw [hp]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  norm_num [V,E,weight,Bwt,eval_finsetSum]
  ring

theorem triangle_gap {z w : ℂ} (hz : (poly V E).eval z = 0)
    (hw : (poly V E).eval w = 0) (hne : w ≠ z) :
    ((9:ℝ)/16)^2 ≤ normSq (w-z) := by
  have h := separation good internal order orders 1 hz hw hne
  rw [triangle_cert,triangle_mass] at h
  linarith

def pairEdge (t : ℝ) : List (Bond ℕ) := [⟨0,1,t⟩]
def pairV : Finset ℕ := {0,1}

theorem pair_poly (t : ℝ) :
    poly pairV (pairEdge t) = 1 + 2 * C (t : ℂ) * X + X ^ 2 := by
  have hp : pairV.powerset = {∅,{0},{1},pairV} := by decide
  unfold poly
  rw [hp]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  norm_num [weight,pairV,pairEdge,Bwt]
  ring

theorem decoupled :
    let p := poly pairV (pairEdge 1)
    p.eval (-1) = 0 ∧ (derivative p).eval (-1) = 0 := by
  dsimp only
  rw [pair_poly]
  norm_num [derivative_add,derivative_mul,derivative_X_pow]

theorem sharp_pair :
    let p := poly pairV (pairEdge 0)
    p.eval Complex.I = 0 ∧ p.eval (-Complex.I) = 0 ∧
    normSq (Complex.I - -Complex.I) = 4 ∧
    normSq ((derivative p).eval Complex.I) = 4 := by
  dsimp only
  rw [pair_poly]
  norm_num [derivative_add,derivative_mul,derivative_X_pow,Complex.I_sq,normSq_apply]

end
end Ising.Example

#check Ising.Example.triangle_gap
#print axioms Ising.Example.triangle_poly
#print axioms Ising.Example.triangle_gap
#print axioms Ising.Example.decoupled
#print axioms Ising.Example.sharp_pair
