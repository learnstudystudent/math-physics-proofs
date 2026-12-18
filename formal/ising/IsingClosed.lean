import IsingBounds

/-! The coefficient bound extends to the closed polydisk. Only affine
sections and the elementary one-sided limit of a quadratic are needed. -/
namespace Ising
open Finset Complex
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def Closed (V : Finset ι) (z : ι → ℂ) : Prop := ∀ i ∈ V, normSq (z i) ≤ 1

theorem quadratic_end (a b c : ℝ) (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ a+t*b+t^2*c) :
    0 ≤ a+b+c := by
  by_contra! bad
  let d := -(a+b+c)
  let M := |b| + 2*|c| + 1 + d
  have hd : 0 < d := neg_pos.mpr bad
  have hdm : d < M := by dsimp [M]; linarith [abs_nonneg b, abs_nonneg c]
  have hm := hd.trans hdm
  let e := d/M
  have he : 0 < e := div_pos hd hm
  have hel : e < 1 := (div_lt_one hm).mpr hdm
  have hem : e*M = d := div_mul_cancel₀ d hm.ne'
  have hh := h (1-e) (by linarith) (by linarith)
  have hc : -c*(2-e) ≤ |c| * 2 :=
    mul_le_mul (neg_le_abs c) (by linarith) (by linarith) (abs_nonneg c)
  have hb : -b-c*(2-e) < M := by dsimp [M]; linarith [neg_le_abs b]
  have ht := mul_lt_mul_of_pos_left hb he
  rw [hem] at ht
  dsimp only [d] at ht
  linarith

theorem affine_end (A B C D : ℂ) (h : ∀ t : ℝ, 0 < t → t < 1 →
    normSq (A + t*B) ≤ normSq (C + t*D)) : normSq (A+B) ≤ normSq (C+D) := by
  let a := normSq C - normSq A
  let b := 2*(dot C D - dot A B)
  let c := normSq D - normSq B
  have he (t : ℝ) : normSq (C+t*D) - normSq (A+t*B) = a+t*b+t^2*c := by
    simp only [a, b, c, dot, normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  have hh := quadratic_end a b c (fun t ht hu => by rw [← he]; exact sub_nonneg.mpr (h t ht hu))
  have h1 := he 1
  simp only [ofReal_one, one_mul, one_pow] at h1
  exact sub_nonneg.mp (h1.symm ▸ hh : 0 ≤ normSq (C+D) - normSq (A+B))

def Sections (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ (z : ι → ℂ) (u : ι), ∃ A B : ℂ, ∀ s : ℂ, f (amp z u s) = A+s*B

theorem closed_comparison (V : Finset ι) {f g : (ι → ℂ) → ℂ}
    (hf : Sections f) (hg : Sections g)
    (h : ∀ z, Inside V z → normSq (f z) ≤ normSq (g z)) :
    ∀ z, Closed V z → normSq (f z) ≤ normSq (g z) := by
  have claim (S : Finset ι) : ∀ z, Closed V z → (∀ i ∈ V, i ∉ S → normSq (z i) < 1) →
      normSq (f z) ≤ normSq (g z) := by
    induction S using Finset.induction_on with
    | empty =>
      intro z _ hi
      exact h z (fun i h' => hi i h' (by simp))
    | @insert u S _ ih =>
      intro z hz hi
      obtain ⟨A,B,hf'⟩ := hf z u
      obtain ⟨C,D,hg'⟩ := hg z u
      have h1 : amp z u 1 = z := by funext i; simp [amp]
      have hx := hf' 1
      have hy := hg' 1
      rw [h1, one_mul] at hx hy
      rw [hx,hy]
      apply affine_end
      intro t ht hu
      rw [← hf', ← hg']
      have ha (i : ι) (hi' : i ∈ V) : normSq (amp z u t i) ≤ 1 := by
        unfold amp
        split
        · rw [normSq_mul, normSq_ofReal]
          exact (mul_le_of_le_one_left (normSq_nonneg _) (by nlinarith : t*t ≤ 1)).trans (hz i hi')
        · simpa using hz i hi'
      apply ih _ ha
      intro i hV hS
      unfold amp
      split
      next =>
        rw [normSq_mul, normSq_ofReal]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hz i hV)) (by nlinarith)
      next hn =>
        simpa using hi i hV (by simp [Ne.symm hn,hS])
  intro z hz
  exact claim V z hz (fun _ hv hn => False.elim (hn hv))

theorem minus_sections (V : Finset ι) (u : ι) (E : List (Bond ι)) :
    Sections (coeffMinus V u E) := by
  intro z v
  let w (S : Finset ι) := weight E (insert u S) * ∏ i ∈ S, z i
  refine ⟨∑ S ∈ (V.erase u).powerset, if v ∈ S then 0 else w S,
          ∑ S ∈ (V.erase u).powerset, if v ∈ S then w S else 0, ?_⟩
  intro s
  unfold coeffMinus amp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [prod_mul_distrib, prod_ite_eq S v (fun _ => s)]
  by_cases h : v ∈ S <;> simp [h,w]
  ring

theorem eliminate_closed {V : Finset ι} {u : ι} (hu : u ∈ V) {E : List (Bond ι)}
    (hE : Good E) {z : ι → ℂ} (hz : Closed V z) :
    ∃ B : ℂ, normSq B ≤ normSq (Z (V.erase u) E z) ∧
      Z V E z = Z (V.erase u) E z + ((atten V u E : ℂ)*z u)*B := by
  refine ⟨coeffMinus V u (strip V u E) z, ?_, ?_⟩
  · rw [← strip_erase V u E z]
    refine closed_comparison V (minus_sections _ _ _) (slice _ _) ?_ z hz
    intro y hy
    apply affine_open
    intro s hs
    rw [← put_exact hu]
    exact inside_nonzero _ _ (strip_good V u E hE).1 _ (put_inside hy u hs)
  · rw [strip_amp V u E z, amp_eq_put, put_exact hu, strip_erase]

end
end Ising
