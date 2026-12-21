import CadFrameCoordinatesPack

namespace Q473Plus.Cad

variable {K L T I : Type*} [Field K] [Field L] [Algebra K L]

noncomputable def frameAdjoin2970 (K : Type*) [Field K] [Algebra K L]
    (r : T → I → L) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range (fun p : T × I => r p.1 p.2))

variable (r : T → I → L) (a : (L ≃ₐ[K] L) → T → T)
    (act : ∀ (σ : L ≃ₐ[K] L) t j, σ (r t j) = r (a σ t) j)

include act in
theorem frameAdjoin_mem2970 (σ : L ≃ₐ[K] L) (z : L) :
    σ z ∈ frameAdjoin2970 K r ↔ z ∈ frameAdjoin2970 K r := by
  have stable (g : L ≃ₐ[K] L) :
      frameAdjoin2970 K r ≤ (frameAdjoin2970 K r).comap g.toAlgHom := by
    unfold frameAdjoin2970
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨t,j⟩,rfl⟩
    change g (r t j) ∈ frameAdjoin2970 K r
    rw [act]
    exact IntermediateField.subset_adjoin K _ (Set.mem_range_self (a g t,j))
  constructor
  · intro hz
    have h : σ.symm (σ z) ∈ frameAdjoin2970 K r := stable σ.symm hz
    simpa using h
  · exact fun hz => stable σ hz

noncomputable def frameAdjoinRestrict2970 :
    (L ≃ₐ[K] L) →* (frameAdjoin2970 K r ≃ₐ[K] frameAdjoin2970 K r) where
  toFun σ :=
    { toFun := fun z => ⟨σ z.val, (frameAdjoin_mem2970 r a act σ z.val).mpr z.property⟩
      invFun := fun z => ⟨σ.symm z.val, (frameAdjoin_mem2970 r a act σ.symm z.val).mpr z.property⟩
      left_inv := fun z => Subtype.ext (σ.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (σ.apply_symm_apply z.val)
      map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      commutes' := fun k => Subtype.ext (σ.commutes k) }
  map_one' := by
    apply AlgEquiv.ext
    intro z
    exact Subtype.ext rfl
  map_mul' := by
    intro σ τ
    apply AlgEquiv.ext
    intro z
    exact Subtype.ext rfl

include act in
theorem frameAdjoinRestrict_apply2970 (σ : L ≃ₐ[K] L) (z : frameAdjoin2970 K r) :
    (frameAdjoinRestrict2970 r a act σ z).val = σ z.val := rfl

end Q473Plus.Cad
