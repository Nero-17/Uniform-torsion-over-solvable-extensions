import SamplesJointClass189

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem markedReflect195 {K L : Type} [Field K] [Field L] [Algebra K L]
    {Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)} [IsSeparated q]
    (a b : markedPoints q K)
    (h : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ a.val =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ b.val) : a = b := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let pair := pullback.lift a.val b.val (a.property.trans b.property.symm)
  have eq : f ≫ pair = (f ≫ a.val) ≫ pullback.diagonal q := by
    apply pullback.hom_ext
    · simp [pair]
    · simp [pair, f, h]
  let lift := pullback.lift f (f ≫ a.val) eq
  let i := pullback.fst pair (pullback.diagonal q)
  haveI : Surjective i :=
    ⟨fun y => ⟨lift (IsLocalRing.closedPoint L), Subsingleton.elim _ y⟩⟩
  haveI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  apply Subtype.ext
  apply (cancel_epi i).mp
  have cond := pullback.condition (f := pair) (g := pullback.diagonal q)
  have ha := congrArg (fun z => z ≫ pullback.fst q q) cond
  have hb := congrArg (fun z => z ≫ pullback.snd q q) cond
  simp [pair] at ha hb
  exact ha.trans hb.symm

#print axioms markedReflect195
end Q473Plus.Effect.Payload
