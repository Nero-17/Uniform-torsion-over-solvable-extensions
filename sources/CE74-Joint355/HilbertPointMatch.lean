import HilbertFrameTransport

namespace Q473Plus.HilbertConeGraph

variable {K V W A B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem point_match (p : A → V) (q : B → W) (T : V ≃ₗ[K] W)
    (nz : ∀ x, p x ≠ 0)
    (h : (fun x : Fin 1 → V => T ∘ x) '' {x | ∃ a : A, ∃ c : K, x 0 = c • p a} =
      {x | ∃ b : B, ∃ c : K, x 0 = c • q b}) :
    ∃ f : A → B, ∀ x, ∃ a : K, a ≠ 0 ∧ T (p x) = a • q (f x) := by
  have matchPoint : ∀ x, ∃ b : B, ∃ a : K, a ≠ 0 ∧ T (p x) = a • q b := by
    intro x
    have mem : (fun _ : Fin 1 => T (p x)) ∈
        {z : Fin 1 → W | ∃ b : B, ∃ c : K, z 0 = c • q b} := by
      rw [← h]
      exact ⟨fun _ => p x, ⟨x, 1, (one_smul K (p x)).symm⟩, rfl⟩
    obtain ⟨b, a, eq⟩ := mem
    change T (p x) = a • q b at eq
    refine ⟨b, a, ?_, eq⟩
    intro ha
    apply nz x
    apply T.injective
    simpa [ha] using eq
  exact ⟨fun x => (matchPoint x).choose, fun x => (matchPoint x).choose_spec⟩

end Q473Plus.HilbertConeGraph
