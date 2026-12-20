import HilbertReal24Connected

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graph24_by_component {K : Type} [Field K] [CharZero K]
    {G P : Scheme.{0}} (p : G ⟶ P) (π : P ⟶ Spec (.of K))
    [UniversallyClosed p] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [Smooth π] [Smooth (p ≫ π)] (refs : SchemeCitations)
    (U : P.OpenCover.{0}) [∀ i, IrreducibleSpace (U.X i)]
    (bij : ∀ i, Function.Bijective (pullback.snd p (U.f i)))
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ P), y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! x : Spec (.of L) ⟶ G, x ≫ p = y) : IsIso p := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) U).mpr fun i => ?_
  have sm : Smooth (pullback.snd p (U.f i) ≫ U.f i ≫ π) := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
    infer_instance
  refine graph24_iso (pullback.snd p (U.f i)) (bij i) (U.f i ≫ π) refs ?_
  intro L _ _ _ y hy
  obtain ⟨x, hx, uniq⟩ := lift L (y ≫ U.f i) (by rw [Category.assoc, hy])
  refine ⟨pullback.lift x y hx, pullback.lift_snd _ _ _, ?_⟩
  intro z hz
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply uniq
    rw [Category.assoc, pullback.condition, ← Category.assoc, hz]
  · rw [pullback.lift_snd, hz]

end Q473Plus.Effect.Payload.HilbertGroup
