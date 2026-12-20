import CommonProjective
import AtlasSectionPointEval
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial
set_option maxHeartbeats 2200000 in
theorem section_equations_image {L : Type} [Field L] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) (U : X.Opens) [Nonempty U] {b : ℕ}
    (E : List (Formula L (Fin b))) (x : Fin b → Γ(X,U))
    (hx : letI := (baseRing π U).toAlgebra
          Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x E) :
    letI := baseField π
    letI := (baseRing π U).toAlgebra
    let y := fun i => imageEquiv π U (x i)
    Algebra.adjoin L (Set.range y) = ⊤ ∧ relations y E := by
  letI := baseField π
  letI := (baseRing π U).toAlgebra
  let e := imageEquiv π U
  let y := fun i => e (x i)
  obtain ⟨full, rel⟩ := hx
  have he : aeval (R := L) y = e.toAlgHom.comp (aeval x) := by
    ext i
    simp [y]
  change Algebra.adjoin L (Set.range y) = ⊤ ∧ relations y E
  constructor
  · rw [Algebra.adjoin_range_eq_range_aeval] at full ⊢
    apply top_unique
    intro r _
    have h : e.symm r ∈ (aeval (R := L) x).range := by rw [full]; trivial
    obtain ⟨p,hp⟩ := h
    refine ⟨p,?_⟩
    rw [he]
    change e (aeval x p) = r
    exact (congrArg e hp).trans (e.apply_symm_apply r)
  · unfold relations at rel ⊢
    rw [← rel,he]
    ext p
    change e (aeval x p) = 0 ↔ aeval x p = 0
    exact ⟨fun h => e.injective (h.trans (map_zero e).symm), fun h => by rw [h,map_zero]⟩
#print axioms section_equations_image
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

