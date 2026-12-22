import Q473Plus.Effect.HyperplaneCover
import Q473Plus.Effect.SpanNormalized
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {m l r : ℕ}

theorem hyperplane_cover_of_spanTest [Infinite Ω] (ref : HermannBound Ω) (c : R → k) (one : R)
    (hc : c one = 1) (a : Fin l → Formula (R ⊕ I) (Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (q : ℕ) (hq : 0 < q) (x : I → Ω)
    (pass : Q473Plus.Effect.Atlas.Query.holds c (hyperplaneQuery one a g q) x)
    (hom : ∀ i, ∃ d, ((a i).poly (familyCoeff c x)).IsHomogeneous d)
    (spanPass : Q473Plus.Effect.Atlas.Query.holds c (spanTest one a) x)
    {X : Scheme.{0}} [IsIntegral X] (D : X.IdealSheafData)
    (U : Fin r → X.affineOpens)
    (π : ∀ i, MvPolynomial (Fin r) Ω →+* Γ(X,(U i).1))
    (surj : ∀ i, Function.Surjective (π i))
    (ker : ∀ i, RingHom.ker (π i) =
      Q473Plus.Effect.Atlas.Query.equations (familyCoeff c x) (normalizedEquations (.inl one) a i))
    (ideal : ∀ i, (Q473Plus.Effect.Atlas.Query.equations (familyCoeff c x) g).map (π i) = D.ideal (U i))
    (i : Fin r) (z : X) (hz : z ∈ (U i).1) :
    ∃ V : X.affineOpens, V ≤ U i ∧ z ∈ V.1 ∧ ∃ t : Γ(X,V.1),
      D.ideal V = Ideal.span {t} ∧ IsRegular t ∧
      ∃ e : Γ(X,V.1) ≃ₗ[Γ(X,V.1)] D.ideal V, ∀ b, (e b : Γ(X,V.1)) = b * t :=
  hyperplane_cover ref c one hc a g q hq x pass
    (spanTest_normalized c one hc a x hom spanPass) D U π surj ker ideal i z hz
end Q473Plus.Effect.Payload


