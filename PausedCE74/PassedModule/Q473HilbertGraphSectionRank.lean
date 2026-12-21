import Q473HilbertGraphSectionTest
import Q473HilbertAffineCoordinateRank
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K J : Type} [Field K] {d : ℕ}
    (ι : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d ⊕ J) K)
    (r : MvPolynomial (Fin d ⊕ J) K →ₐ[K] MvPolynomial (Fin d) K)
    (v : J → MvPolynomial (Fin d) K)

theorem hilbertGraphSectionRank473
    (h : r.comp ι = AlgHom.id K (MvPolynomial (Fin d) K))
    (hv : ∀ j, r (X (Sum.inr j)) = v j)
    (js : List J) (I : Ideal (MvPolynomial (Fin d ⊕ J) K))
    (hgen : I = Ideal.span {q | q ∈ js.map (fun j => X (Sum.inr j) - ι (v j))})
    [I.IsPrime] {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]
    [Algebra (MvPolynomial (Fin d ⊕ J) K ⧸ I) F]
    [IsFractionRing (MvPolynomial (Fin d ⊕ J) K ⧸ I) F]
    [IsScalarTower K (MvPolynomial (Fin d ⊕ J) K ⧸ I) F]
    (e : F ≃ₐ[K] E) : (d : Cardinal) ≤ Algebra.trdeg K E :=
  hilbertAffineCoordinateRank473 ((Ideal.Quotient.mkₐ K I).comp ι)
    (hilbertGraphSectionTest473 ι r v h hv js I hgen) e

end Q473Plus.Effect.Payload
