import Q473VolumeGenericImage

open CategoryTheory AlgebraicGeometry Module Q473Plus.Volume.Cartier
namespace Q473Plus.Effect.Payload

theorem volume_generic_pull_rank {ι : Type} {j : ℕ} (Y : Resolution ι j)
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ)) (D : X.Modules)
    (e : stalkSpace (linePower D j) (genericPoint X) ≃ₗ[X.functionField] X.functionField)
    (sectionOf : Y.regular → Γ(linePower D j, ⊤))
    {F : Type} [Field F] [Algebra ℂ F] (P : Submodule ℂ F)
    {L : Type} [AddCommGroup L] [Module ℂ L]
    (g : L →ₗ[ℂ] P) (hg : Function.Injective g)
    (pull : P →ₗ[ℂ] Y.M) (regular : ∀ t, pull t ∈ Y.regular)
    (incl : F →+* X.functionField) (read : Y.M → X.functionField)
    (unit : X.functionFieldˣ)
    (compat : ∀ t, read (pull t) = (unit : X.functionField) * incl t.val) :
    letI := baseField π
    ∀ germ : Y.regular →ₗ[ℂ] X.functionField,
      (∀ s, germ s = e (genericValue (linePower D j) (sectionOf s))) →
      (∀ t, germ ⟨pull t, regular t⟩ = read (pull t)) →
      (↑(LinearMap.range germ) : Set X.functionField) ⊆
        Set.range (e ∘ genericValue (linePower D j)) ∧
      finrank ℂ L ≤ finrank ℂ (LinearMap.range germ) ∧
      finrank ℂ (LinearMap.ker germ) + finrank ℂ L ≤ finrank ℂ Y.regular := by
  letI := baseField π
  intro germ eval agree
  obtain ⟨lift, eq⟩ := volume_generic_image Y π D e sectionOf germ eval
  let f := germ.rangeRestrict.comp ((pull.codRestrict Y.regular regular).comp g)
  have hi : Function.Injective f := by
    intro a b hab
    have h : germ ⟨pull (g a), regular (g a)⟩ =
        germ ⟨pull (g b), regular (g b)⟩ := congrArg Subtype.val hab
    rw [agree, agree, compat, compat] at h
    exact hg (Subtype.ext (incl.injective (mul_left_cancel₀ unit.ne_zero h)))
  have hr : finrank ℂ L ≤ finrank ℂ (LinearMap.range germ) :=
    LinearMap.finrank_le_finrank_of_injective hi
  exact ⟨lift, hr, by omega⟩

#print axioms volume_generic_pull_rank
end Q473Plus.Effect.Payload
