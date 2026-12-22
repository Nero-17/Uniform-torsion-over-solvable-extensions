import Q473Plus.Effect.GeometricIso

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem hilbertPointEquality {X Y S : Scheme.{0}} [IsReduced X]
    (p : Y ⟶ S) [IsSeparated p] (f g : X ⟶ Y) (base : f ≫ p = g ≫ p)
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ X),
      x ≫ f = x ≫ g) : f = g := by
  let pair := pullback.lift f g base
  let i := pullback.fst pair (pullback.diagonal p)
  haveI : Surjective i := by
    apply Q473Plus.Effect.Atlas.geometric_surjective
    intro L _ _ x
    have hx : x ≫ pair = (x ≫ f) ≫ pullback.diagonal p := by
      apply pullback.hom_ext
      · simp [pair]
      · simp [pair, points L x]
    exact ⟨pullback.lift x (x ≫ f) hx, pullback.lift_fst _ _ _⟩
  haveI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  apply (cancel_epi i).mp
  have h := pullback.condition (f := pair) (g := pullback.diagonal p)
  have hf := congrArg (fun a => a ≫ pullback.fst p p) h
  have hg := congrArg (fun a => a ≫ pullback.snd p p) h
  simp [pair] at hf hg
  exact hf.trans hg.symm

end Q473Plus.Effect.Payload
