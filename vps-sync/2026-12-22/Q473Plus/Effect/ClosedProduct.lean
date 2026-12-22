import Q473Plus.Effect.ProductMem
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {X B Y : Scheme.{0}} [IsAffine B] (f : X ⟶ B ⨯ Y) [IsClosedImmersion f]

theorem closed_product_mem (U : Y.Opens) (hu : IsAffineOpen U)
    (R : Subring Γ(X,(f ≫ prod.snd) ⁻¹ᵁ U))
    (hl : ∀ b : Γ(B,⊤), X.presheaf.map (homOfLE le_top).op ((f ≫ prod.fst).appTop b) ∈ R)
    (hr : ∀ c : Γ(Y,U), (f ≫ prod.snd).app U c ∈ R)
    (x : Γ(X,(f ≫ prod.snd) ⁻¹ᵁ U)) : x ∈ R := by
  let q : B ⨯ Y ⟶ Y := prod.snd
  have hf : IsAffineHom q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  obtain ⟨y,rfl⟩ := f.app_surjective _ (hu.preimage q) x
  refine product_mem U hu (R.comap (f.app (q ⁻¹ᵁ U)).hom) ?_ hr y
  intro b
  change f.app (q ⁻¹ᵁ U) ((B ⨯ Y).presheaf.map (homOfLE le_top).op
    ((prod.fst : B ⨯ Y ⟶ B).appTop b)) ∈ R
  erw [← ConcreteCategory.comp_apply,f.naturality]
  exact hl b

theorem embedded_mem (π : X ⟶ B) (g : X ⟶ Y) [IsClosedImmersion (prod.lift π g)]
    (U : Y.Opens) (hu : IsAffineOpen U) (R : Subring Γ(X,g ⁻¹ᵁ U))
    (hl : ∀ b : Γ(B,⊤), X.presheaf.map (homOfLE le_top).op (π.appTop b) ∈ R)
    (hr : ∀ c : Γ(Y,U), g.app U c ∈ R) (x : Γ(X,g ⁻¹ᵁ U)) : x ∈ R := by
  have aux := closed_product_mem (prod.lift π g) U hu
  rw [prod.lift_fst,prod.lift_snd] at aux
  exact aux R hl hr x
end
end Q473Plus.Effect.Payload
