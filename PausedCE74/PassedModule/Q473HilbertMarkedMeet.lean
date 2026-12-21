import Q473HilbertRelativePivotCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem hilbertMarkedMeet473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X P : Scheme.{0}} {p : X ⟶ Spec (.of K)} (emb : X ⟶ P)
    (z : markedPoints p L) (a : Spec (.of L) ⟶ P) (ha : a = z.val ≫ emb) :
    Nonempty ↥(pullback (prod.lift p emb)
      (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) a)) := by
  have comm : z.val ≫ prod.lift p emb =
      𝟙 (Spec (.of L)) ≫ prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) a := by
    rw [Category.id_comp]
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, z.property]
    · simp only [Category.assoc, prod.lift_snd, ha]
  let lift := pullback.lift z.val (𝟙 (Spec (.of L))) comm
  exact ⟨lift (⊥ : PrimeSpectrum L)⟩

#print axioms hilbertMarkedMeet473
end Q473Plus.Effect.Payload
