import RisingWindow

/-! Seed the power induction of Sharpness at the first failing exponent.
The definitions T,F,U and their step are restated here because they are private. -/
namespace Rising
open Polynomial Finset Sharpness

private def F (m : ℕ) (a b c s : ℤ) :=
  (s-a)*a^m + (s-b)*b^m - 2*(s-c)*c^m

private def T (m : ℕ) (b c s : ℤ) := (s-b)*b^m - (s-c)*c^m

private def U (m : ℕ) (a b c d s : ℤ) := a^m + b^m - 2*c^m + d^m - s^m

private theorem step (m : ℕ) (a b c d s : ℤ)
    (ha : 0 ≤ a) (hc : a ≤ c) (hb : c ≤ b)
    (hbs : b ≤ s) (hd : 0 ≤ d) (hds : d ≤ s)
    (he : a+b = 2*c+2) (hs : 0 < s)
    (prev : 0 ≤ T m b c s ∧ 0 ≤ F m a b c s ∧ U m a b c d s < 0) :
    0 ≤ T (m+1) b c s ∧ 0 ≤ F (m+1) a b c s ∧ U (m+1) a b c d s < 0 := by
  obtain ⟨ht, hf, hu⟩ := prev
  have hc0 := le_trans ha hc
  have hb0 := le_trans hc0 hb
  have p := mul_nonneg (sub_nonneg.mpr hbs) (pow_nonneg hb0 m)
  have tstep : T (m+1) b c s = c*T m b c s + (b-c)*((s-b)*b^m) := by
    unfold T
    simp only [pow_succ]
    ring
  have fstep : F (m+1) a b c s = a*F m a b c s +
      2*(c-a)*T m b c s + (a+b-2*c)*((s-b)*b^m) := by
    unfold F T
    simp only [pow_succ]
    ring
  have ustep : U (m+1) a b c d s = s*U m a b c d s -
      F m a b c s - (s-d)*d^m := by
    unfold F U
    simp only [pow_succ]
    ring
  rw [tstep, fstep, ustep]
  refine ⟨add_nonneg (mul_nonneg hc0 ht) (mul_nonneg (sub_nonneg.mpr hb) p), ?_, ?_⟩
  · exact add_nonneg (add_nonneg (mul_nonneg ha hf)
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc)) ht))
      (mul_nonneg (by omega) p)
  · exact sub_neg_of_lt (lt_of_lt_of_le (sub_neg_of_lt
      (lt_of_lt_of_le (mul_neg_of_pos_of_neg hs hu) hf))
      (mul_nonneg (sub_nonneg.mpr hds) (pow_nonneg hd m)))


private def seeded (n r : ℕ) : Prop :=
  let x : ℤ := (n:ℤ)+1
  let a := x*(x-1)
  let b := (x+1)*(x+2)
  let c := x*(x+1)
  let d := 2*(x^2-1)
  let s := 2*x^2
  0 ≤ T r b c s ∧ 0 ≤ F r a b c s ∧ U r a b c d s < 0

private theorem seed (n : ℕ) (hn : 3 ≤ n) (hu : n ≤ 22) : seeded n (stop n) := by
  rcases (show n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold seeded
    decide +kernel

private theorem induction_sign (n m : ℕ) (hn : 3 ≤ n) (hu : n ≤ 22) (hm : stop n ≤ m) :
    seeded n m := by
  let x : ℤ := (n:ℤ)+1
  let a := x*(x-1)
  let b := (x+1)*(x+2)
  let c := x*(x+1)
  let d := 2*(x^2-1)
  let s := 2*x^2
  have hx : (4:ℤ) ≤ x := by unfold x; omega
  have ha : 0 ≤ a := by unfold a; nlinarith
  have hc : a ≤ c := by unfold a c; nlinarith
  have hb : c ≤ b := by unfold b c; nlinarith
  have hbs : b ≤ s := by unfold b s; nlinarith
  have hd : 0 ≤ d := by unfold d; nlinarith
  have hds : d ≤ s := by unfold d s; linarith
  have he : a+b = 2*c+2 := by unfold a b c; ring
  have hs : 0 < s := by unfold s; nlinarith
  induction m,hm using Nat.le_induction with
  | base => exact seed n hn hu
  | succ m _ ih => exact step m a b c d s ha hc hb hbs hd hds he hs ih

theorem negative (m n : ℕ) (hn : 3 ≤ n) (hm : stop n ≤ m) :
    (delta m n).coeff 2 < 0 := by
  by_cases hu : n ≤ 22
  · have q := (induction_sign n m hn hu hm).2.2
    unfold delta
    have hc : (2:ℤ)^m * (R m (n-1) * R m (n+1) - R m n ^ 2).coeff 2 < 0 := by
      rw [pow_two, coeff_sub, mul_sub,
          product m (n-1) (n+1) (by omega) (by omega),
          product m n n (by omega) (by omega), Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_add, Nat.cast_one]
      dsimp [U] at q
      convert q using 1
      ring_nf
    exact neg_of_mul_neg_right hc (by positivity)
  have h := stop_cond n
  exact Sharpness.above_cubic m n (by omega) (by omega)

end Rising
