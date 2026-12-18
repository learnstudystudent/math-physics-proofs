import IsingThreeSharp

/-! The extremizer is realized by a two-edge path. -/
namespace Ising.Three
open Finset Complex Polynomial
open Ising.Example (V)
noncomputable section

def path (t : ℝ) : List (Bond ℕ) := [⟨0,1,t⟩,⟨1,2,t⟩]

theorem path_admissible {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    Good (path t) ∧ Internal V (path t) ∧ ConnectedAt V (path t) t := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    simp [path] at he
    rcases he with rfl | rfl <;> exact ⟨ht,hu.le⟩
  · intro e he
    simp [path] at he
    rcases he with rfl | rfl <;> simp [V]
  intro S hs hne
  have h12 : 0 ∉ S ∧ 1 ∈ S ∨ 0 ∈ S ∧ 1 ∉ S ∨ 1 ∉ S ∧ 2 ∈ S ∨ 1 ∈ S ∧ 2 ∉ S := by
    have hn : ¬ (0 ∈ S ∧ 1 ∈ S ∧ 2 ∈ S) := by
      rintro ⟨h0,h1,h2⟩
      apply hs.2
      intro i hi
      simp [V] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    obtain ⟨i,hi⟩ := hne
    have hi' := hs.1 hi
    simp [V] at hi'
    have h : 0 ∈ S ∨ 1 ∈ S ∨ 2 ∈ S := by
      rcases hi' with rfl | rfl | rfl <;> simp [hi]
    by_cases h1 : 1 ∈ S
    · by_cases h0 : 0 ∈ S
      · exact .inr (.inr (.inr ⟨h1,fun hu' => hn ⟨h0,h1,hu'⟩⟩))
      · exact .inl ⟨h0,h1⟩
    rcases h with h | h | h
    · exact .inr (.inl ⟨h,h1⟩)
    · contradiction
    · exact .inr (.inr (.inl ⟨h1,h⟩))
  rcases h12 with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨1,hb,⟨0,1,t⟩,by simp [path],Or.inr ⟨rfl,ha⟩,le_rfl⟩
  · exact ⟨0,ha,⟨0,1,t⟩,by simp [path],Or.inl ⟨rfl,hb⟩,le_rfl⟩
  · exact ⟨2,hb,⟨1,2,t⟩,by simp [path],Or.inr ⟨rfl,ha⟩,le_rfl⟩
  · exact ⟨1,ha,⟨1,2,t⟩,by simp [path],Or.inl ⟨rfl,hb⟩,le_rfl⟩

theorem sharp_path {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    IsLeast (distances (path t)) (sharp t) := by
  obtain ⟨he,hv,hc⟩ := path_admissible ht hu
  obtain ⟨h,hh⟩ := sharp_gap he hv ht hu hc
  have hm : extremal (path t) t := by simp [extremal,path,pair,between]
  exact ⟨hh.mpr hm,fun _ hd => h _ hd⟩

/-- Least squared chord distance over all qualifying three-site models and root pairs. -/
theorem sharp_over_models {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    IsLeast {d : ℝ | ∃ E : List (Bond ℕ), Good E ∧ Internal V E ∧ ConnectedAt V E t ∧
      d ∈ distances E} ((1-t)*(3+t)) := by
  obtain ⟨he,hv,hc⟩ := path_admissible ht hu
  refine ⟨⟨path t,he,hv,hc,(sharp_path ht hu).1⟩,?_⟩
  rintro d ⟨E,hE,hV,hC,hd⟩
  exact (sharp_gap hE hV ht hu hC).1 d hd

end
end Ising.Three

#print Ising.Three.sharp
#print Ising.Three.extremal
#print Ising.Three.path
#check Ising.Three.sharp_gap
#check Ising.Three.sharp_path
#check Ising.Three.sharp_over_models
#print axioms Ising.Three.sharp_gap
#print axioms Ising.Three.sharp_path
#print axioms Ising.Three.sharp_over_models
