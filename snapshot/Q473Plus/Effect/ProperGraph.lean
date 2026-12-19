import Q473Plus.Effect.GraphIso
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

theorem geometric_injective
    (inj : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Injective (fun g : Spec (.of L) ⟶ X => g ≫ f)) : UniversallyInjective f := by
  rw [UniversallyInjective.iff_diagonal, surjective_iff]
  intro z
  let L := AlgebraicClosure ((pullback f f).residueField z)
  let φ := Spec.map (CommRingCat.ofHom (algebraMap ((pullback f f).residueField z) L)) ≫
    (pullback f f).fromSpecResidueField z
  have he : φ ≫ pullback.fst f f = φ ≫ pullback.snd f f :=
    inj L (by simp [pullback.condition])
  have ht : φ = (φ ≫ pullback.fst f f) ≫ pullback.diagonal f := by cat_disch
  refine ⟨(φ ≫ pullback.fst f f) (IsLocalRing.closedPoint L), ?_⟩
  change ((φ ≫ pullback.fst f f) ≫ pullback.diagonal f) (IsLocalRing.closedPoint L) = z
  rw [← ht]
  exact (pullback f f).fromSpecResidueField_apply z _

theorem proper_graph_iso [IsProper f] [IsReduced X] [IsIntegral Y] [CharZero Y.functionField]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L],
      Function.Bijective (fun g : Spec (.of L) ⟶ X => g ≫ f)) : IsIso f := by
  have := geometric_surjective f (fun L _ _ => (points L).2)
  have := geometric_injective f (fun L _ _ => (points L).1)
  have := LocallyQuasiFinite.of_injective f.injective
  have := IsFinite.of_isProper_of_locallyQuasiFinite f
  let e := (Equiv.ofBijective f ⟨f.injective, f.surjective⟩).toHomeomorphOfContinuousClosed
    f.continuous f.isClosedMap
  have : IrreducibleSpace X := e.irreducibleSpace_iff.mpr inferInstance
  have := isIntegral_of_irreducibleSpace_of_isReduced X
  exact finite_graph_iso f normal points
end
end Q473Plus.Effect.Payload
