import ReturnNat76

open AlgebraicGeometry CategoryTheory MvPolynomial
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem return_open77 {X : Scheme.{0}} {U V : X.Opens} (inc : V ≤ U)
    {σ k : Type} [CommRing k] (J : Ideal (MvPolynomial σ k))
    (q : MvPolynomial σ k →+* Γ(X,U)) (sq : Function.Surjective q)
    (u : Γ(X,U) →+* (MvPolynomial σ k ⧸ J))
    (hc : ∀ c : k, u (q (C c)) = Ideal.Quotient.mk J (C c))
    (hx : ∀ t : σ, u (q (MvPolynomial.X t)) = Ideal.Quotient.mk J (MvPolynomial.X t))
    (pivot : σ)
    [Algebra Γ(X,U) Γ(X,V)]
    [IsLocalization.Away (q (MvPolynomial.X pivot)) Γ(X,V)]
    (restrict : algebraMap Γ(X,U) Γ(X,V) = (X.presheaf.map (homOfLE inc).op).hom)
    {B : Type*} [CommRing B] [Algebra (MvPolynomial σ k ⧸ J) B]
    [IsLocalization.Away (Ideal.Quotient.mk J (MvPolynomial.X pivot)) B] :
    ∃ v : Γ(X,V) →+* B,
      (algebraMap (MvPolynomial σ k ⧸ J) B).comp u =
        v.comp (X.presheaf.map (homOfLE inc).op).hom ∧
      ∀ a, v (X.presheaf.map (homOfLE inc).op (q a)) =
        algebraMap (MvPolynomial σ k ⧸ J) B (Ideal.Quotient.mk J a) := by
  let r := (algebraMap (MvPolynomial σ k ⧸ J) B).comp u
  have hunit : IsUnit (r (q (MvPolynomial.X pivot))) := by
    dsimp only [r, RingHom.comp_apply]
    rw [hx]
    exact IsLocalization.Away.algebraMap_isUnit (S := B) (Ideal.Quotient.mk J (MvPolynomial.X pivot))
  let v : Γ(X,V) →+* B := IsLocalization.Away.lift (q (MvPolynomial.X pivot)) hunit
  have hv (a : Γ(X,U)) : v (X.presheaf.map (homOfLE inc).op a) = r a := by
    change v ((X.presheaf.map (homOfLE inc).op).hom a) = r a
    rw [← restrict]
    exact IsLocalization.Away.lift_eq (q (MvPolynomial.X pivot)) hunit a
  refine ⟨v, ?_, ?_⟩
  · apply return_ext76 q sq
    · intro c
      exact (hv (q (C c))).symm
    · intro t
      exact (hv (q (MvPolynomial.X t))).symm
  · have hu : u.comp q = Ideal.Quotient.mk J := by
      apply MvPolynomial.ringHom_ext
      · exact hc
      · exact hx
    intro a
    rw [hv]
    exact congrArg (algebraMap (MvPolynomial σ k ⧸ J) B) (DFunLike.congr_fun hu a)

end Cartier473

