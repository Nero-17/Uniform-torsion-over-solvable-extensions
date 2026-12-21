import CommonQuotient
import MainOverlapRead984
import MainActualParameters984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open MvPolynomial Atlas Atlas.Query CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem mainQuotientCoordinates984 {L R : Type} [Field L] [CommRing R] [Algebra L R]
    {m : ℕ} (E : List (Formula L (Fin m))) (e : affineEquations E ≃ₐ[L] R) :
    let x := fun i => e (Ideal.Quotient.mkₐ L (equationIdeal E) (MvPolynomial.X i))
    Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x E := by
  let x := fun i => e (Ideal.Quotient.mkₐ L (equationIdeal E) (MvPolynomial.X i))
  let q := Ideal.Quotient.mkₐ L (equationIdeal E)
  have eq : aeval (R := L) x = e.toAlgHom.comp q := by
    ext i : 1
    exact aeval_X x i
  change Algebra.adjoin L (Set.range x) = ⊤ ∧ relations x E
  constructor
  · rw [Algebra.adjoin_range_eq_range_aeval,eq]
    apply top_unique
    intro a _
    obtain ⟨b,rfl⟩ := e.surjective a
    obtain ⟨p,hp⟩ := Ideal.Quotient.mkₐ_surjective L (equationIdeal E) b
    exact ⟨p,congrArg e hp⟩
  · change RingHom.ker (aeval (R := L) x).toRingHom = equationIdeal E
    rw [eq]
    have ker : RingHom.ker (e.toAlgHom.comp q).toRingHom = RingHom.ker q.toRingHom := by
      ext p
      change e (q p) = 0 ↔ q p = 0
      rw [← map_zero e,e.injective.eq_iff]
    exact ker.trans (Ideal.Quotient.mkₐ_ker L (equationIdeal E))

theorem mainActualOverlapRead984 {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType π]
    (W : X.Opens) [Nonempty W] (aff : IsAffineOpen W)
    {m c : ℕ} (z : Fin c → L) (E : List (Formula K (Fin m ⊕ Fin c)))
    (l s i k : Fin m)
    (test : Query.holds id (sectionGlueParam E l s i k) (algebraMap L Ω ∘ z)) :
    letI := baseField π
    letI := (baseRing π W).toAlgebra
    let P := E.map (specializeGraphParameter z)
    ∀ (e : affineEquations P ≃ₐ[L] Γ(X,W)),
      let x := fun j => imageEquiv π W (e (Ideal.Quotient.mkₐ L (equationIdeal P) (MvPolynomial.X j)))
      ∀ (a b : imageRing π W) (u : (imageRing π W)ˣ),
        (x l = a ∧ x s = b ∧ x i = 1 ∧ x k = (u : imageRing π W)) →
        a = b * (u : imageRing π W) ∧
        ∀ (v : imageRing π W →ₐ[L] Ω) (d : ℕ),
          v (a^d) = v (b^d) * v ((u : imageRing π W)^d) := by
  letI := baseField π
  letI := (baseRing π W).toAlgebra
  letI : Algebra.FiniteType L (imageRing π W) := mainAffineImageFinite984 π W aff
  let P := E.map (specializeGraphParameter z)
  dsimp only
  intro e a b u pos
  let iso := e.trans (imageEquiv π W)
  let x := fun j => iso (Ideal.Quotient.mkₐ L (equationIdeal P) (MvPolynomial.X j))
  obtain ⟨full,rel⟩ := mainQuotientCoordinates984 P iso
  exact mainOverlapRead984 z E l s i k x full rel a b u pos test

#print axioms mainActualOverlapRead984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
