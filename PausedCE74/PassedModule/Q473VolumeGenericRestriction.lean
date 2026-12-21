import Q473VolumeGenericPullRank
import Q473VolumeActualRatioDimension

open CategoryTheory AlgebraicGeometry Module Q473Plus.Volume.Cartier
namespace Q473Plus.Effect.Payload

theorem volume_generic_restriction {ι : Type} {j d : ℕ} (Y : Resolution ι j)
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ)) (D : X.Modules)
    (hj : 0 < j) (tr : letI := baseField π
                       Algebra.trdeg ℂ X.functionField = d)
    (e : stalkSpace (linePower D j) (genericPoint X) ≃ₗ[X.functionField] X.functionField)
    (sectionOf : Y.regular → Γ(linePower D j, ⊤))
    {F : Type} [Field F] [Algebra ℂ F] (P : Submodule ℂ F)
    {L : Type} [AddCommGroup L] [Module ℂ L]
    (g : L →ₗ[ℂ] P) (hg : Function.Injective g)
    (pull : P →ₗ[ℂ] Y.M) (regular : ∀ t, pull t ∈ Y.regular)
    (incl : F →+* X.functionField) (read : Y.M → X.functionField)
    (unit : X.functionFieldˣ)
    (compat : ∀ t, read (pull t) = (unit : X.functionField) * incl t.val)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (small : finrank ℂ W < finrank ℂ L) :
    letI := baseField π
    ∀ germ : Y.regular →ₗ[ℂ] X.functionField,
      (∀ s, germ s = e (genericValue (linePower D j) (sectionOf s))) →
      (∀ t, germ ⟨pull t, regular t⟩ = read (pull t)) →
      ∀ res : LinearMap.range germ →ₗ[ℂ] W,
      (∀ h : LinearMap.range germ, h.val ≠ 0 → res h = 0 →
        IntermediateField.adjoin ℂ
          (Set.range fun t : LinearMap.range germ => t.val / h.val) = ⊤) →
      ratioDimension π D = d := by
  letI := baseField π
  intro germ eval agree res generate
  obtain ⟨lift, rank, _⟩ := volume_generic_pull_rank Y π D e sectionOf P g hg pull
    regular incl read unit compat germ eval agree
  have noninj : ¬ Function.Injective res := by
    intro hi
    exact (small.trans_le rank).not_ge (LinearMap.finrank_le_finrank_of_injective hi)
  unfold Function.Injective at noninj
  push Not at noninj
  obtain ⟨a, b, hab, hne⟩ := noninj
  have hn : (a-b).val ≠ 0 := fun h => sub_ne_zero.mpr hne (Subtype.ext h)
  have hz : res (a-b) = 0 := by rw [map_sub, hab, sub_self]
  exact volume_actual_ratio_dimension π D hj tr e (↑(LinearMap.range germ) : Set X.functionField)
    lift (a-b) hn (generate (a-b) hn hz)

#print axioms volume_generic_restriction
end Q473Plus.Effect.Payload
