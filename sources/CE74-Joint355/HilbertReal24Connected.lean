import HilbertGraphIso
import HilbertReduced
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {G P : Scheme.{0}}

theorem graph24_integral (p : G ⟶ P) [UniversallyClosed p]
    (bij : Function.Bijective p) [IrreducibleSpace P]
    (q : G ⟶ Spec (.of K)) [Smooth q] : IsIntegral G := by
  let homeo : G ≃ₜ P :=
    (Equiv.ofBijective p bij).toHomeomorphOfContinuousClosed p.continuous p.isClosedMap
  exact (isIntegral_iff_irreducibleSpace_and_isReduced G).mpr
    ⟨homeo.irreducibleSpace_iff.mpr inferInstance,
      Q473Plus.Effect.RankTables.smoothReduced q⟩

theorem graph24_iso [CharZero K] (p : G ⟶ P) [UniversallyClosed p]
    (bij : Function.Bijective p) [IrreducibleSpace P]
    (π : P ⟶ Spec (.of K)) [Smooth π] [Smooth (p ≫ π)]
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p] (refs : SchemeCitations)
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ P), y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! x : Spec (.of L) ⟶ G, x ≫ p = y) : IsIso p := by
  letI : IsIntegral P := (isIntegral_iff_irreducibleSpace_and_isReduced P).mpr
    ⟨inferInstance, Q473Plus.Effect.RankTables.smoothReduced π⟩
  letI : IsIntegral G := graph24_integral p bij (p ≫ π)
  exact hilbert_graph_iso p π refs lift

end Q473Plus.Effect.Payload.HilbertGroup
