import Q473Plus.Effect.GeneralEquiv

namespace Q473Plus.Effect.Degree
open UniformBombieriLang.BirationalTypes

theorem transport_product {k K L I : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (F : I → IntermediateField k K)
    (gt : ∀ i, GeneralType k (F i)) (all : iSup F = ⊤) (e : K ≃ₐ[k] L) :
    ∃ G : I → IntermediateField k L, (∀ i, GeneralType k (G i)) ∧ iSup G = ⊤ := by
  refine ⟨fun i => (F i).map e.toAlgHom,
    fun i => Atlas.general_type_equiv ((F i).equivMap e.toAlgHom) (gt i), ?_⟩
  rw [← IntermediateField.map_iSup, all]
  exact top_unique fun x _ => ⟨e.symm x, trivial, e.apply_symm_apply x⟩

end Q473Plus.Effect.Degree
