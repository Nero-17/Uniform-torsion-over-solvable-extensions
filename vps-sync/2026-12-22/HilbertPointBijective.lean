import Mathlib.LinearAlgebra.Basis.Basic

namespace Q473Plus.HilbertConeGraph

variable {K V W A B : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem point_bijective (p : A → V) (q : B → W) (T : V ≃ₗ[K] W) (f : A → B)
    (pts : ∀ x, ∃ a : K, a ≠ 0 ∧ T (p x) = a • q (f x))
    (sp : ∀ x y : A, ∀ a b : K, a ≠ 0 → a • p x = b • p y → x = y)
    (sq : ∀ x y : B, ∀ a b : K, a ≠ 0 → a • q x = b • q y → x = y)
    (h : (fun x : Fin 1 → V => T ∘ x) '' {x | ∃ a : A, ∃ c : K, x 0 = c • p a} =
      {x | ∃ b : B, ∃ c : K, x 0 = c • q b}) : Function.Bijective f := by
  constructor
  · intro x y e
    obtain ⟨a, _, ha⟩ := pts x
    obtain ⟨b, hb, hy⟩ := pts y
    apply sp x y b a hb
    apply T.injective
    rw [map_smul, map_smul, ha, hy, e, smul_smul, smul_smul, mul_comm b a]
  · intro y
    have mem : (fun _ : Fin 1 => q y) ∈
        (fun x : Fin 1 → V => T ∘ x) '' {x | ∃ a : A, ∃ c : K, x 0 = c • p a} := by
      rw [h]
      exact ⟨y, 1, (one_smul K (q y)).symm⟩
    obtain ⟨x, ⟨a, c, hx⟩, he⟩ := mem
    obtain ⟨b, _, hb⟩ := pts a
    refine ⟨a, (sq y (f a) 1 (c * b) one_ne_zero ?_).symm⟩
    have eq : T (x 0) = q y := congrFun he 0
    rw [hx, map_smul, hb, smul_smul] at eq
    exact (one_smul K (q y)).trans eq.symm

end Q473Plus.HilbertConeGraph
