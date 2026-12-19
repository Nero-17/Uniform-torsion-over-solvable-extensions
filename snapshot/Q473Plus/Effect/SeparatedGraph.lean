import Q473Plus.Effect.ProperGraph
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section

private theorem integral_elements_descend {A B F L : Type} [CommRing A] [CommRing B]
    [Field F] [Field L] [Algebra A F] [IsFractionRing A F] [IsIntegrallyClosed A]
    (p : A →+* B) (j : B →+* L) (hj : Function.Injective j)
    (φ : F →+* L) (hφ : Function.Surjective φ)
    (comm : ∀ x, φ (algebraMap A F x) = j (p x)) :
    letI := p.toAlgebra
    Function.Surjective (algebraMap A (integralClosure A B)) := by
  let e := RingEquiv.ofBijective φ ⟨φ.injective, hφ⟩
  let ψ := e.symm.toRingHom.comp j
  let := p.toAlgebra
  have hc : (algebraMap A F).comp (RingHom.id A) = ψ.comp (algebraMap A B) := by
    ext x
    exact e.symm_apply_eq.mpr (comm x).symm |>.symm
  intro b
  have hi : _root_.IsIntegral A b.val := b.property
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.map_of_comp_eq (RingHom.id A) ψ hc hi)
  refine ⟨a, Subtype.ext (hj ?_)⟩
  change j (p a) = j b.val
  rw [← comm, ha]
  exact e.apply_symm_apply _

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f]

set_option backward.isDefEq.respectTransparency false in
theorem separated_graph_iso [CharZero Y.functionField]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Bijective (fun g : Spec (.of L) ⟶ X => g ≫ f)) : IsIso f := by
  have := geometric_surjective f (fun L _ _ => (points L).2)
  have := geometric_injective f (fun L _ _ => (points L).1)
  have := LocallyQuasiFinite.of_injective f.injective
  have bir := graphField_surjective f (fun L _ _ => (points L).1)
  have : Surjective f.fromNormalization := by
    rw [surjective_iff]
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨f.toNormalization x, by change (f.toNormalization ≫ f.fromNormalization) x = _; simp⟩
  have : IsClosedImmersion f.fromNormalization := by
    refine isClosedImmersion_iff_isAffineHom.mpr ⟨inferInstance, ?_⟩
    intro U hU
    by_cases h : Nonempty U
    · obtain ⟨y,hy⟩ := h.some
      obtain ⟨x,rfl⟩ := f.surjective y
      have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x,hy⟩⟩
      have := normal U hU h
      have := functionField_isFractionRing_of_isAffineOpen Y U hU
      rw [f.fromNormalization_app hU]
      apply Function.Surjective.comp (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).inv).2
      exact integral_elements_descend (f.app U).hom
        (X.germToFunctionField (f ⁻¹ᵁ U)).hom (X.germToFunctionField_injective _)
        (graphField f) bir (graphField_comm f U)
    · have hu : U = ⊥ := by
        ext x
        exact iff_of_false (fun hx => h ⟨⟨x,hx⟩⟩) id
      subst U
      intro b
      exact ⟨0, @Subsingleton.elim Γ(f.normalization, ⊥) inferInstance _ _⟩
  have := isIso_of_isClosedImmersion_of_surjective f.fromNormalization
  apply (isIso_iff_isOpenImmersion_and_surjective f).mpr
  refine ⟨?_,inferInstance⟩
  exact f.toNormalization_fromNormalization ▸
    (inferInstance : IsOpenImmersion (f.toNormalization ≫ f.fromNormalization))
end
end Q473Plus.Effect.Payload
