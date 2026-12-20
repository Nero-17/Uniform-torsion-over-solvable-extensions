import HilbertReal24Top
import HilbertReal24ByComponent

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graph24_local_top {K : Type} [Field K] [CharZero K]
    {G P : Scheme.{0}} (p : G ⟶ P) (π : P ⟶ Spec (.of K))
    [UniversallyClosed p] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [Smooth π] [Smooth (p ≫ π)] (refs : SchemeCitations)
    (U : P.OpenCover.{0}) [∀ i, IrreducibleSpace (U.X i)]
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ P), y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! x : Spec (.of L) ⟶ G, x ≫ p = y) : IsIso p := by
  refine graph24_by_component p π refs U (fun i => ?_) lift
  apply graph24_top (pullback.snd p (U.f i)) (U.f i ≫ π)
  intro L _ _ _ y hy
  obtain ⟨x, hx, uniq⟩ := lift L (y ≫ U.f i) (by rw [Category.assoc, hy])
  refine ⟨pullback.lift x y hx, pullback.lift_snd _ _ _, ?_⟩
  intro z hz
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply uniq
    rw [Category.assoc, pullback.condition, ← Category.assoc, hz]
  · rw [pullback.lift_snd, hz]

#print axioms graph24_local_top
end Q473Plus.Effect.Payload.HilbertGroup
