import DoubleReturn90

open AlgebraicGeometry CategoryTheory
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem principal_return94 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (U : P.affineOpens)
    {R : Type*} [CommRing R] (q : R →+* Γ(P,U.1)) (sq : Function.Surjective q)
    (J K : Ideal R) (t : R) (defK : K = Ideal.span ({t} : Set R) ⊔ J)
    (zJ : ∀ a ∈ J, i.app U.1 (q a) = 0)
    (u : Γ(X,i ⁻¹ᵁ U.1) →+* (R ⧸ J))
    (hu : ∀ a, u (i.app U.1 (q a)) = Ideal.Quotient.mk J a)
    (aff : IsAffineOpen (i ⁻¹ᵁ U.1))
    (principal : RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom =
      Ideal.span ({i.app U.1 (q t)} : Set Γ(X,i ⁻¹ᵁ U.1))) :
    Ideal.map q K = (d ≫ i).ker.ideal U ∧
    Ideal.map q J = i.ker.ideal U ∧
    ∃ v : Γ(D,(d ≫ i) ⁻¹ᵁ U.1) →+* (R ⧸ K),
      ∀ a, v ((d ≫ i).app U.1 (q a)) = Ideal.Quotient.mk K a := by
  have inc : J ≤ K := by rw [defK]; exact le_sup_right
  have ht : t ∈ K := by
    rw [defK]
    exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton t))
  have kill : RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom ≤
      RingHom.ker ((Ideal.Quotient.factor inc).comp u) := by
    rw [principal, Ideal.span_le]
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    apply RingHom.mem_ker.mpr
    rw [RingHom.comp_apply, hu]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hG : Ideal.span (insert t (J : Set R)) = K := by
    rw [Ideal.span_insert, Ideal.span_eq, defK]
  have zK : ∀ a ∈ insert t (J : Set R), (d ≫ i).app U.1 (q a) = 0 := by
    intro a ha
    change (d.app (i ⁻¹ᵁ U.1)).hom (i.app U.1 (q a)) = 0
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · apply RingHom.mem_ker.mp
      rw [principal]
      exact Ideal.subset_span (Set.mem_singleton _)
    · rw [zJ a ha, map_zero]
  obtain ⟨v, _, hv, eqK, eqJ, _⟩ := double_return90 d i U q sq J K inc
    (J : Set R) (insert t (J : Set R)) (Ideal.span_eq J) hG zJ zK u hu
    (d.app_surjective _ aff) kill
  exact ⟨eqK, eqJ, v, hv⟩

end Cartier473
