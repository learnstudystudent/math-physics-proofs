import IsingFront

/-! Alignment of the one-site pinned partition functions at a boundary zero.
The proof uses neither analytic limits nor a square root in the complex plane. -/
namespace Ising
open Finset Complex
noncomputable section
variable {ι : Type*} [DecidableEq ι]

theorem pin (V : Finset ι) (E : List (Bond ι)) (z : ι → ℂ) (u : ι) :
    Z V E (amp z u 0) = Z (V.erase u) E z := by
  by_cases h : u ∈ V
  · rw [amp_eq_put, put_exact h]
    simp
  · rw [erase_eq_of_notMem h]
    unfold Z
    apply sum_congr rfl
    intro S hS
    have hn : u ∉ S := fun hu => h ((mem_powerset.mp hS) hu)
    rw [term_amp, ite_eq_right hn, one_mul]

theorem damp (V : Finset ι) (E : List (Bond ι)) (z : ι → ℂ) (u : ι) (s : ℂ) :
    Z V E (amp z u (1-s)) = (1-s)*Z V E z + s*Z (V.erase u) E z := by
  obtain ⟨A,B,h⟩ := slice V E z u
  have h0 := h 0
  have h1 := h 1
  rw [pin, zero_mul, add_zero] at h0
  rw [show amp z u 1 = z by funext i; simp [amp], one_mul] at h1
  rw [h, h0, h1]
  ring

theorem amp_closed {V : Finset ι} {z : ι → ℂ} (hz : Closed V z)
    (u : ι) {s : ℂ} (hs : normSq s ≤ 1) : Closed V (amp z u s) := by
  intro i hi
  unfold amp
  split
  · rw [normSq_mul]
    exact le_trans (mul_le_of_le_one_left (normSq_nonneg _) hs) (hz i hi)
  · simpa using hz i hi

theorem disk_dot {x y : ℂ} (h : normSq (x-y) ≤ normSq y) : 0 ≤ dot x y := by
  have hx := normSq_nonneg x
  have he : normSq (x-y) = normSq x + normSq y - 2*dot x y := by
    simp only [normSq_apply, sub_re, sub_im, dot]
    ring
  linarith

theorem small_step (a b M : ℝ) (hm : 0 < M)
    (h : ∀ t : ℝ, 0 < t → t*M ≤ 1 → 0 ≤ a+t*b) : 0 ≤ a := by
  by_contra! ha
  let c := |b| + 1 + (-a)*M
  have hp : 0 < -a := neg_pos.mpr ha
  have hc : 0 < c := by dsimp [c]; positivity
  let t := (-a)/c
  have ht : 0 < t := div_pos hp hc
  have ht' : t*c = -a := div_mul_cancel₀ _ hc.ne'
  have hm' : t*M ≤ 1 := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_le_one hc]
    dsimp [c]
    linarith [abs_nonneg b]
  have hbc : b < c := by dsimp [c]; linarith [le_abs_self b, mul_pos hp hm]
  have hl := mul_lt_mul_of_pos_left hbc ht
  linarith [h t ht hm']

/-- All one-site contributions at a zero have nonnegative pairwise dot products
after each tangential perturbation b = 1+ia. -/
theorem rotate_nonneg {V : Finset ι} {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} (hz : Closed V z) (h0 : Z V E z = 0)
    (u : ι) {v : ι} (hv : v ∈ V) (a : ℝ) :
    0 ≤ dot ((⟨1,a⟩ : ℂ)*Z (V.erase u) E z) (Z (V.erase v) E z) := by
  let b : ℂ := ⟨1,a⟩
  let x := b*Z (V.erase u) E z
  let y := Z (V.erase v) E z
  let w := b*(Z ((V.erase v).erase u) E z - y)
  change 0 ≤ dot x y
  apply small_step _ (dot x w) (1+a^2) (by positivity)
  intro t ht hM
  have hs : normSq (1-t*b) ≤ 1 := by
    have he : normSq (1-t*b) = 1 - 2*t + t*(t*(1+a^2)) := by
      simp only [b, normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re,
        ofReal_im, one_re, one_im]
      ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hM ht.le]
  have hd := disk_dot (closed_disk hv hE (amp_closed hz u hs))
  have hu : Z V E (amp z u (1-t*b)) = t*x := by
    rw [damp,h0]
    unfold x
    ring
  have hw : Z (V.erase v) E (amp z u (1-t*b)) = y + t*w := by
    rw [damp]
    unfold w y
    ring
  rw [hu,hw,dot_scale,dot_symm x,dot_add,dot_scale,dot_symm y,dot_symm w] at hd
  exact nonneg_of_mul_nonneg_right hd ht

theorem align {V : Finset ι} {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} (hz : Closed V z) (h0 : Z V E z = 0)
    (u : ι) {v : ι} (hv : v ∈ V) :
    let x := Z (V.erase u) E z
    let y := Z (V.erase v) E z
    0 ≤ dot x y ∧ dot x y ^ 2 = normSq x * normSq y := by
  let x := Z (V.erase u) E z
  let y := Z (V.erase v) E z
  let d := x.re*y.im - x.im*y.re
  have ha (a : ℝ) : 0 ≤ dot x y + a*d := by
    have hh := rotate_nonneg hE hz h0 u hv a
    change 0 ≤ dot ((⟨1,a⟩ : ℂ)*x) y at hh
    have he : dot ((⟨1,a⟩ : ℂ)*x) y = dot x y + a*d := by
      simp only [d, dot, mul_re, mul_im]
      ring
    rwa [he] at hh
  have hd : d = 0 := by
    by_contra h
    have he := ha ((-dot x y - 1)/d)
    rw [div_mul_cancel₀ _ h] at he
    linarith
  change 0 ≤ dot x y ∧ dot x y ^ 2 = normSq x * normSq y
  constructor
  · simpa using ha 0
  · have he : dot x y ^ 2 + d^2 = normSq x * normSq y := by
      simp only [d,dot,normSq_apply]
      ring
    simpa [hd] using he

end
end Ising

#check Ising.align
#print axioms Ising.align
