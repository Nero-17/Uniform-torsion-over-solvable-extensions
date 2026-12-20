import Mathlib.AlgebraicGeometry.Pullbacks

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {F H X U T : Scheme.{u}}

/-- A Cartesian comparison of the framed and universal families induces
an isomorphism on fibres over every test scheme. -/
noncomputable def frameFamilyFiberIso
    {p : X ⟶ F} {i : X ⟶ U} {q : F ⟶ H} {π : U ⟶ H}
    (h : IsPullback p i q π) (x : T ⟶ F) :
    pullback x p ≅ pullback (x ≫ q) π :=
  ((IsPullback.of_hasPullback x p).paste_vert h).isoPullback

theorem frameFamilyFiberIso_hom_fst
    {p : X ⟶ F} {i : X ⟶ U} {q : F ⟶ H} {π : U ⟶ H}
    (h : IsPullback p i q π) (x : T ⟶ F) :
    (frameFamilyFiberIso h x).hom ≫ pullback.fst _ _ = pullback.fst x p :=
  ((IsPullback.of_hasPullback x p).paste_vert h).isoPullback_hom_fst

end Q473Plus.Effect.FiniteProof.Project19
