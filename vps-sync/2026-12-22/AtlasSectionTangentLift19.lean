import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

theorem tangent_lift19 {S : Type} [CommRing S] [Algebra L S]
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (E : List (Formula L (Fin b))) (rel : relations x E) (y : Fin b → S)
    (vanish : ∀ p ∈ E, chartExpression y p = 0) :
    ∃ v : R →ₐ[L] S, ∀ i, v (x i) = y i := by
  let f := (aeval (R := L) x).toRingHom
  let g := (aeval (R := L) y).toRingHom
  have onto : Function.Surjective f := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro r
    have h : r ∈ (aeval (R := L) x).range := by rw [full]; trivial
    exact h
  have ker : RingHom.ker f ≤ RingHom.ker g := by
    rw [show RingHom.ker f = _ from rel]
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact RingHom.mem_ker.mpr ((expression_aeval y p).trans (vanish p hp))
  let v := f.liftOfSurjective onto ⟨g,ker⟩
  have e (p : MvPolynomial (Fin b) L) : v (aeval x p) = aeval y p :=
    f.liftOfSurjective_comp_apply onto ⟨g,ker⟩ p
  refine ⟨⟨v,fun a => ?_⟩,fun i => ?_⟩
  · simpa using e (C a)
  · simpa using e (MvPolynomial.X i)
#print axioms tangent_lift19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
