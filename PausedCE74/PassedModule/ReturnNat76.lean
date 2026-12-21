import AmbientReturn74

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload MvPolynomial
namespace Cartier473

theorem return_ext76 {σ k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    (q : MvPolynomial σ k →+* A) (sq : Function.Surjective q)
    (l r : A →+* B)
    (hc : ∀ c : k, l (q (C c)) = r (q (C c)))
    (hx : ∀ t : σ, l (q (MvPolynomial.X t)) = r (q (MvPolynomial.X t))) :
    l = r := by
  have he : l.comp q = r.comp q := by
    apply MvPolynomial.ringHom_ext
    · exact hc
    · exact hx
  apply RingHom.ext
  intro a
  obtain ⟨b, rfl⟩ := sq a
  exact DFunLike.congr_fun he b

variable {S X : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem return_nat76 (i : X ⟶ P) [IsClosedImmersion i] (j : Fin m)
    (aff : IsAffineOpen (π₂ ⁻¹ᵁ coordOpen j))
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (pull : IsPullback (Spec.map (CommRingCat.ofHom (ambientCoeff26 (S := S) j)))
      (Spec.map ((π₂).app (coordOpen j))) (Spec.map f) (Spec.map g))
    (generate : Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) = ⊤)
    (J : Ideal (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤)))
    (u : Γ(X, i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) →+*
      (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤) ⧸ J))
    (V : X.Opens) (inc : V ≤ i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j))
    {B : Type*} [CommRing B]
    (res : (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤) ⧸ J) →+* B)
    (v : Γ(X,V) →+* B)
    (hc : ∀ c : Γ(S, ⊤), u (i.app (π₂ ⁻¹ᵁ coordOpen j)
      (ambientEval26 (S := S) j (C c))) = Ideal.Quotient.mk J (C c))
    (hx : ∀ t : {k : Fin m // k ≠ j}, u (i.app (π₂ ⁻¹ᵁ coordOpen j)
      (ambientEval26 (S := S) j (MvPolynomial.X t))) = Ideal.Quotient.mk J (MvPolynomial.X t))
    (vc : ∀ c : Γ(S, ⊤), v (X.presheaf.map (homOfLE inc).op
      (i.app (π₂ ⁻¹ᵁ coordOpen j) (ambientEval26 (S := S) j (C c)))) =
        res (Ideal.Quotient.mk J (C c)))
    (vx : ∀ t : {k : Fin m // k ≠ j}, v (X.presheaf.map (homOfLE inc).op
      (i.app (π₂ ⁻¹ᵁ coordOpen j) (ambientEval26 (S := S) j (MvPolynomial.X t)))) =
        res (Ideal.Quotient.mk J (MvPolynomial.X t))) :
    res.comp u = v.comp (X.presheaf.map (homOfLE inc).op).hom := by
  have sq : Function.Surjective ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom.comp
      (ambientEval26 (S := S) j)) :=
    (i.app_surjective _ aff).comp (ambient_spec67 j f g pull generate)
  apply return_ext76 _ sq
  · intro c
    exact (congrArg res (hc c)).trans (vc c).symm
  · intro t
    exact (congrArg res (hx t)).trans (vx t).symm

end Cartier473
