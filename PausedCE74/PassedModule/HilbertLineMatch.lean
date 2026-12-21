import Mathlib.LinearAlgebra.Projectivization.Basic

namespace Q473Plus.HilbertConeGraph

variable {K V W A B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem line_match (p : A → V) (q : B → W) (T : V ≃ₗ[K] W) (f : A → B)
    (pts : ∀ x, ∃ a : K, a ≠ 0 ∧ T (p x) = a • q (f x))
    (sq : ∀ x y : B, ∀ a b : K, a ≠ 0 → a • q x = b • q y → x = y)
    (m : A) (n : B)
    (h : (fun x : Fin 1 → V => T ∘ x) '' {x | ∃ c : K, x 0 = c • p m} =
      {x | ∃ c : K, x 0 = c • q n}) : f m = n := by
  obtain ⟨a, ha, he⟩ := pts m
  have hm : (fun _ : Fin 1 => T (p m)) ∈ {x : Fin 1 → W | ∃ c : K, x 0 = c • q n} := by
    rw [← h]
    exact ⟨fun _ => p m, ⟨1, (one_smul K (p m)).symm⟩, rfl⟩
  obtain ⟨b, hb⟩ := hm
  exact sq (f m) n a b ha (he.symm.trans hb)

end Q473Plus.HilbertConeGraph
