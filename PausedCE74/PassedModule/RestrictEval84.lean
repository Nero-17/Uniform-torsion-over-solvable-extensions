import Cover26
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {I : Type}
    (i : X ⟶ S ⨯ projective I) [IsClosedImmersion i]
    (j : I) (V : X.Opens) (h : V ≤ i ⁻¹ᵁ (standard_open09 S j).1)

private theorem eval_ext90 {A B σ : Type*} [CommRing A] [CommRing B]
    (r : MvPolynomial σ A →+* B) (c : A →+* B) (v : σ → B)
    (hc : ∀ a, r (MvPolynomial.C a) = c a) (hx : ∀ k, r (MvPolynomial.X k) = v k)
    (p : MvPolynomial σ A) : r p = MvPolynomial.eval₂ c v p := by
  have e : r = MvPolynomial.eval₂Hom c v := by
    ext x
    · rw [RingHom.comp_apply, RingHom.comp_apply, hc, MvPolynomial.eval₂Hom_C]
    · rw [hx]
      change v x = MvPolynomial.eval₂ c v (MvPolynomial.X x)
      rw [MvPolynomial.eval₂_X]
  exact DFunLike.congr_fun e p

set_option backward.isDefEq.respectTransparency false in
theorem restrict_eval84 (p : MvPolynomial I Γ(S, ⊤)) :
    chart_restrict26 i j V h p =
      MvPolynomial.eval₂
        ((X.presheaf.map (homOfLE h).op).hom.comp (chart_coeff24 i j))
        (fun k => (i.appLE (standard_open09 S j).1 V h).hom
          (linear07_coord S j k)) p := by
  refine eval_ext90 _ _ _ ?_ ?_ p
  · intro a
    exact congrArg (X.presheaf.map (homOfLE h).op).hom (chart_eval24_C i j a)
  · exact chart_restrict26_X i j V h

end Cartier473
