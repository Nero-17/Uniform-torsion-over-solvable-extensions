import HilbertReal24Connected

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {G P : Scheme.{0}}

theorem graph24_top (p : G ⟶ P) (π : P ⟶ Spec (.of K))
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ P), y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! x : Spec (.of L) ⟶ G, x ≫ p = y) : Function.Bijective p := by
  have lifts (L : Type) [Field L] [IsAlgClosed L] (y : Spec (.of L) ⟶ P) :
      ∃! x : Spec (.of L) ⟶ G, x ≫ p = y := by
    letI := (Spec.preimage (y ≫ π)).hom.toAlgebra
    exact lift L y (Spec.map_preimage (y ≫ π)).symm
  have hi : UniversallyInjective p := by
    apply geometric_injective
    intro L _ _ a b e
    obtain ⟨x, _, hx⟩ := lifts L (b ≫ p)
    exact (hx a e).trans (hx b rfl).symm
  have hs : Surjective p := by
    apply geometric_surjective
    intro L _ _ y
    exact (lifts L y).exists
  exact ⟨p.injective, p.surjective⟩

theorem graph24_iso_of_lift [CharZero K] (p : G ⟶ P) [UniversallyClosed p]
    [IrreducibleSpace P] (π : P ⟶ Spec (.of K)) [Smooth π] [Smooth (p ≫ π)]
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p] (refs : SchemeCitations)
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ P), y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! x : Spec (.of L) ⟶ G, x ≫ p = y) : IsIso p :=
  graph24_iso p (graph24_top p π lift) π refs lift

#print axioms graph24_iso_of_lift
end Q473Plus.Effect.Payload.HilbertGroup
