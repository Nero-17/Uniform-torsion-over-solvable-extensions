import Q473Plus.Effect.ValuationChart
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.PurelyInseparable.Basic

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section

theorem integral_in_fraction {A B F L : Type} [CommRing A] [CommRing B]
    [Field F] [Field L] [Algebra A F] [IsFractionRing A F] [IsIntegrallyClosed A]
    (p : A →+* B) (hp : p.Finite) (j : B →+* L) (hj : Function.Injective j)
    (φ : F →+* L) (hφ : Function.Surjective φ)
    (comm : ∀ x, φ (algebraMap A F x) = j (p x)) : Function.Surjective p := by
  let e := RingEquiv.ofBijective φ ⟨φ.injective, hφ⟩
  let ψ := e.symm.toRingHom.comp j
  let := p.toAlgebra
  have hc : (algebraMap A F).comp (RingHom.id A) = ψ.comp (algebraMap A B) := by
    ext x
    exact e.symm_apply_eq.mpr (comm x).symm |>.symm
  intro b
  have hi : _root_.IsIntegral A b := hp.to_isIntegral b
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.map_of_comp_eq (RingHom.id A) ψ hc hi)
  refine ⟨a, hj ?_⟩
  rw [← comm, ha]
  exact e.apply_symm_apply _

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [Surjective f]

theorem graph_generic : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.surjective.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)

def graphField : Y.functionField →+* X.functionField :=
  (Y.presheaf.stalkSpecializes (specializes_of_eq (graph_generic f)) ≫
    f.stalkMap (genericPoint X)).hom

set_option backward.isDefEq.respectTransparency false in
theorem graphField_comm (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (a : Γ(Y,U)) :
    graphField f (Y.germToFunctionField U a) =
      X.germToFunctionField (f ⁻¹ᵁ U) (f.app U a) := by
  unfold graphField Scheme.germToFunctionField
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  erw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]

set_option backward.isDefEq.respectTransparency false in
theorem finite_birational_iso [IsFinite f]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (bir : Function.Surjective (graphField f)) : IsIso f := by
  have : IsClosedImmersion f := by
    refine isClosedImmersion_iff_isAffineHom.mpr ⟨inferInstance, ?_⟩
    intro U hU
    by_cases h : Nonempty U
    · obtain ⟨y,hy⟩ := h.some
      obtain ⟨x,rfl⟩ := f.surjective y
      have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x,hy⟩⟩
      have := normal U hU h
      have := functionField_isFractionRing_of_isAffineOpen Y U hU
      exact integral_in_fraction (f.app U).hom (f.finite_app U hU)
        (X.germToFunctionField (f ⁻¹ᵁ U)).hom (X.germToFunctionField_injective _)
        (graphField f) bir (graphField_comm f U)
    · have hu : U = ⊥ := by
        ext x
        exact iff_of_false (fun hx => h ⟨⟨x,hx⟩⟩) id
      subst U
      intro b
      exact ⟨0, @Subsingleton.elim Γ(X, ⊥) inferInstance _ _⟩
  exact isIso_of_isClosedImmersion_of_surjective f

set_option backward.isDefEq.respectTransparency false in
theorem graphField_spec :
    Spec.map (CommRingCat.ofHom (graphField f)) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  change Spec.map (Y.presheaf.stalkSpecializes (specializes_of_eq (graph_generic f)) ≫
    f.stalkMap (genericPoint X)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

set_option backward.isDefEq.respectTransparency false in
theorem graphField_surjective [CharZero Y.functionField]
    (inj : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Injective (fun g : Spec (.of L) ⟶ X => g ≫ f)) :
    Function.Surjective (graphField f) := by
  let := (graphField f).toAlgebra
  have : IsPurelyInseparable Y.functionField X.functionField := by
    rw [isPurelyInseparable_iff_subsingleton_emb, subsingleton_iff]
    intro σ τ
    apply AlgHom.toRingHom_injective
    suffices h : CommRingCat.ofHom σ.toRingHom = CommRingCat.ofHom τ.toRingHom from
      congrArg CommRingCat.Hom.hom h
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    apply inj (AlgebraicClosure X.functionField)
    dsimp
    rw [Category.assoc, Category.assoc, ← graphField_spec f,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    have e : CommRingCat.ofHom (graphField f) ≫ CommRingCat.ofHom σ.toRingHom =
        CommRingCat.ofHom (graphField f) ≫ CommRingCat.ofHom τ.toRingHom := by
      ext a
      exact (σ.commutes a).trans (τ.commutes a).symm
    erw [e]
    rfl
  exact IsPurelyInseparable.surjective_algebraMap_of_isSeparable Y.functionField X.functionField

omit [IsIntegral X] [IsIntegral Y] [Surjective f] in
theorem geometric_surjective
    (onto : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Surjective (fun g : Spec (.of L) ⟶ X => g ≫ f)) : Surjective f := by
  rw [surjective_iff]
  intro y
  let L := AlgebraicClosure (Y.residueField y)
  let p := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) L)) ≫
    Y.fromSpecResidueField y
  obtain ⟨g,hg⟩ := onto L p
  change g ≫ f = p at hg
  refine ⟨g (IsLocalRing.closedPoint L), ?_⟩
  change (g ≫ f) (IsLocalRing.closedPoint L) = y
  rw [hg]
  exact Y.fromSpecResidueField_apply y _

omit [Surjective f] in
theorem finite_graph_iso [IsFinite f] [CharZero Y.functionField]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Bijective (fun g : Spec (.of L) ⟶ X => g ≫ f)) : IsIso f := by
  have := geometric_surjective f (fun L _ _ => (points L).2)
  exact finite_birational_iso f normal (graphField_surjective f (fun L _ _ => (points L).1))
end
end Q473Plus.Effect.Payload
