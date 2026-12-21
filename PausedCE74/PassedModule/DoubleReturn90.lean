import ReturnSections55

open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem descend_return90 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (sf : Function.Surjective f) (r : A →+* C)
    (h : RingHom.ker f ≤ RingHom.ker r) :
    ∃ v : B →+* C, ∀ a, v (f a) = r a := by
  let e := RingHom.quotientKerEquivOfSurjective sf
  let l := Ideal.Quotient.lift (RingHom.ker f) r h
  refine ⟨l.comp e.symm.toRingHom, ?_⟩
  intro a
  change l (e.symm (e (Ideal.Quotient.mk (RingHom.ker f) a))) = r a
  rw [e.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem double_return90 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (U : P.affineOpens)
    {R : Type*} [CommRing R] (q : R →+* Γ(P,U.1)) (sq : Function.Surjective q)
    (J K : Ideal R) (inc : J ≤ K) (F G : Set R)
    (hF : Ideal.span F = J) (hG : Ideal.span G = K)
    (zJ : ∀ a ∈ F, i.app U.1 (q a) = 0)
    (zK : ∀ a ∈ G, (d ≫ i).app U.1 (q a) = 0)
    (u : Γ(X,i ⁻¹ᵁ U.1) →+* (R ⧸ J))
    (hu : ∀ a, u (i.app U.1 (q a)) = Ideal.Quotient.mk J a)
    (sd : Function.Surjective (d.app (i ⁻¹ᵁ U.1)).hom)
    (kill : RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom ≤
      RingHom.ker ((Ideal.Quotient.factor inc).comp u)) :
    ∃ v : Γ(D,(d ≫ i) ⁻¹ᵁ U.1) →+* (R ⧸ K),
      (∀ b, v (d.app (i ⁻¹ᵁ U.1) b) = Ideal.Quotient.factor inc (u b)) ∧
      (∀ a, v ((d ≫ i).app U.1 (q a)) = Ideal.Quotient.mk K a) ∧
      Ideal.map q K = (d ≫ i).ker.ideal U ∧
      Ideal.map q J = i.ker.ideal U ∧
      Ideal.map (i.app U.1).hom (Ideal.map q K) =
        RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom := by
  obtain ⟨v, hv⟩ := descend_return90 (d.app (i ⁻¹ᵁ U.1)).hom sd
    ((Ideal.Quotient.factor inc).comp u) kill
  have compat (a : R) : v ((d ≫ i).app U.1 (q a)) = Ideal.Quotient.mk K a := by
    change v ((d.app (i ⁻¹ᵁ U.1)).hom (i.app U.1 (q a))) = _
    rw [hv, RingHom.comp_apply, hu]
    rfl
  obtain ⟨eqJ, eqK, eqD, _⟩ := return_sections55 d i U q sq J K F G hF hG zJ zK u v hu compat
  exact ⟨v, hv, compat, eqK, eqJ, eqD⟩

end Cartier473
