import RisingSmall
import RisingFailure

/-! The exact validity diagram, with the polynomials of Paper.classification.
The centre is n, so the three consecutive row indices are n-1, n, n+1. -/
namespace Rising
open Polynomial Finset Sharpness

def allowed (m n : ℕ) : Prop := 2 ≤ m ∧ (n ≤ 2 ∨ m < stop n)

theorem strict (m n : ℕ) (hn : 0 < n) (h : allowed m n) : Strict m n := by
  obtain ⟨hl,h⟩ := h
  have hs := stop_cond n
  by_cases he : m ≤ 3
  · intro j hj hj'
    have hq := Paper.strict_support m n j (by omega) hn
    dsimp only at hq
    simp only [Paper.rising_eq] at hq
    exact hq.2.1.mpr ⟨hj,hj'⟩
  rcases (show n=1 ∨ n=2 ∨ 3 ≤ n by omega) with rfl | rfl | hn'
  · exact small_one m (by omega)
  · exact small_two m (by omega)
  exact window m n hn' (by omega) (by omega) (by omega)

theorem row_equivalence (m n : ℕ) (hn : 0 < n) : Good m n ↔ allowed m n := by
  constructor
  · intro h
    have hl : 2 ≤ m := by
      by_contra he
      exact not_low m n hn (by omega) h
    refine ⟨hl,?_⟩
    by_contra he
    exact (negative m n (by omega) (by omega)).not_ge (h 2)
  · exact fun h => good_of_strict hn (strict m n hn h)

/-- For any fixed exponent >= 4, the first failure is also the start of permanent failure. -/
def firstBad (m : ℕ) :=
  if m = 4 then 23 else if m = 5 then 7 else if m = 6 then 5 else
  if m ≤ 10 then 4 else 3

theorem high_iff (m n : ℕ) (hm : 4 ≤ m) (hn : 0 < n) :
    allowed m n ↔ n < firstBad m := by
  have hs := stop_cond n
  unfold allowed firstBad
  split_ifs <;> omega

theorem explicit_rows (m n : ℕ) (hn : 0 < n) :
    (∀ j : ℕ, 0 ≤ (Paper.rising m (n-1) * Paper.rising m (n+1) - Paper.rising m n ^ 2).coeff j)
    ↔ m = 2 ∨ m = 3 ∨ (4 ≤ m ∧ n < firstBad m) := by
  simp only [Paper.rising_eq]
  change Good m n ↔ _
  rw [row_equivalence m n hn]
  by_cases h4 : 4 ≤ m
  · rw [high_iff m n h4 hn]
    omega
  have h := stop_cond n
  unfold allowed
  omega

theorem strict_support (m n j : ℕ) (hn : 0 < n) (hv : allowed m n) :
    let t := (Paper.rising m (n-1) * Paper.rising m (n+1) - Paper.rising m n ^ 2).coeff j
    0 ≤ t ∧ (0 < t ↔ 1 ≤ j ∧ j ≤ 2*n) ∧ (t = 0 ↔ j = 0 ∨ 2*n < j) := by
  simp only [Paper.rising_eq]
  change 0 ≤ (delta m n).coeff j ∧ _ ∧ _
  by_cases h : 1 ≤ j ∧ j ≤ 2*n
  · have hpos := strict m n hn hv j h.1 h.2
    exact ⟨hpos.le,iff_of_true hpos h,iff_of_false hpos.ne' (by omega)⟩
  · have hz : j = 0 ∨ 2*n < j := by omega
    have he := zero_boundary m n j hn hz
    exact ⟨he.ge,iff_of_false (not_lt.mpr he.le) h,iff_of_true he hz⟩

theorem permanent_failure (m n : ℕ) (hm : 4 ≤ m) (hn : firstBad m ≤ n) :
    (Paper.rising m (n-1) * Paper.rising m (n+1) - Paper.rising m n ^ 2).coeff 2 < 0 := by
  have h3 : 3 ≤ n := by unfold firstBad at hn; split_ifs at hn <;> omega
  have h := (high_iff m n hm (by omega)).not.mpr (not_lt.mpr hn)
  unfold allowed at h
  simp only [Paper.rising_eq]
  exact negative m n h3 (by omega)

theorem tails (m s : ℕ) :
    (∀ r j : ℕ, s ≤ r →
      0 ≤ (Paper.rising m r * Paper.rising m (r+2) - Paper.rising m (r+1) ^ 2).coeff j)
    ↔ m = 2 ∨ m = 3 := by
  constructor
  · intro h
    have hh := (explicit_rows m (s+23) (by omega)).mp (fun j => h (s+22) j (by omega))
    have hmax : firstBad m ≤ 23 := by unfold firstBad; split_ifs <;> omega
    omega
  · intro h r j _
    exact (Paper.classification m).mpr h (r+1) j (by omega)

end Rising

#print Rising.stop
#print Rising.firstBad
#print Rising.allowed
#check Rising.zero_power
#check Rising.first_power
#check Rising.explicit_rows
#check Rising.strict_support
#check Rising.permanent_failure
#check Rising.tails
#print axioms Rising.zero_power
#print axioms Rising.first_power
#print axioms Rising.explicit_rows
#print axioms Rising.strict_support
#print axioms Rising.permanent_failure
#print axioms Rising.tails
