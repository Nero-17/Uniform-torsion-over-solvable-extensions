import Q473Plus.Effect.CoordinateMul
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Field K] {X : Scheme.{0}} (g : X ⟶ projective I)

abbrev live := {i : I // Nonempty (g ⁻¹ᵁ coordOpen i)}
abbrev projectiveOpen (i : live g) := g ⁻¹ᵁ coordOpen i.val
abbrev projectiveRatio (i j : live g) : Γ(X,projectiveOpen g j) :=
  g.app _ (coordRatio i.val j.val)

theorem projective_cover : iSup (projectiveOpen g) = ⊤ := by
  apply top_unique
  intro x _
  have h : g x ∈ iSup (coordOpen (I := I)) := by rw [coord_cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,⟨⟨x,hi⟩⟩⟩,hi⟩

theorem projective_cut (i j : live g) :
    projectiveOpen g j ⊓ projectiveOpen g i = X.basicOpen (projectiveRatio g i j) := by
  unfold projectiveRatio
  rw [← Scheme.preimage_basicOpen,← coord_cut]
  rfl

theorem projective_affine (π : X ⟶ Spec (CommRingCat.of K))
    [IsClosedImmersion (prod.lift π g)] (i : live g) :
    IsAffineOpen (projectiveOpen g i) := by
  have ha : IsAffineHom g := by
    have hf : IsAffineHom (prod.snd : Spec (CommRingCat.of K) ⨯ projective I ⟶ projective I) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) inferInstance
    rw [← prod.lift_snd π g]
    infer_instance
  exact (coord_affine i.val).preimage g

theorem projective_mul (x : X) (i j k : live g) (hj : x ∈ projectiveOpen g j)
    (hk : x ∈ projectiveOpen g k) :
    X.presheaf.germ _ x hj (projectiveRatio g i j) *
    X.presheaf.germ _ x hk (projectiveRatio g j k) =
    X.presheaf.germ _ x hk (projectiveRatio g i k) := by
  have q := congrArg (g.stalkMap x) (ratio_mul (g x) i.val j.val k.val hj hk)
  erw [map_mul,g.germ_stalkMap_apply,g.germ_stalkMap_apply,g.germ_stalkMap_apply] at q
  exact q
end
end Q473Plus.Effect.Payload
