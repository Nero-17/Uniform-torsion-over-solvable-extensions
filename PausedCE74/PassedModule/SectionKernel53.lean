import Mathlib

open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem map_composite_kernel53 {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (q : R →+* A) (f : A →+* B) (sq : Function.Surjective q)
    (I : Ideal R) (h : I = RingHom.ker (f.comp q)) :
    Ideal.map q I = RingHom.ker f := by
  have hc : RingHom.ker (f.comp q) = Ideal.comap q (RingHom.ker f) := by
    ext a
    simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]
  rw [h, hc]
  exact Ideal.map_comap_of_surjective q sq _

set_option backward.isDefEq.respectTransparency false in
theorem section_kernel53 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (U : P.affineOpens)
    {R : Type*} [CommRing R] (q : R →+* Γ(P,U.1)) (sq : Function.Surjective q)
    (J K : Ideal R)
    (hJ : J = RingHom.ker ((i.app U.1).hom.comp q))
    (hK : K = RingHom.ker (((d ≫ i).app U.1).hom.comp q)) :
    Ideal.map q J = i.ker.ideal U ∧
    Ideal.map q K = (d ≫ i).ker.ideal U ∧
    Ideal.map (i.app U.1).hom (Ideal.map q K) =
      RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom ∧
    ∀ n : ℕ, Ideal.map (i.app U.1).hom (Ideal.map q (K ^ n ⊔ J)) =
      (RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom) ^ n := by
  have hj := map_composite_kernel53 q (i.app U.1).hom sq J hJ
  have hk := map_composite_kernel53 q ((d ≫ i).app U.1).hom sq K hK
  have hd : Ideal.map (i.app U.1).hom (Ideal.map q K) =
      RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom := by
    apply map_composite_kernel53 (i.app U.1).hom (d.app (i ⁻¹ᵁ U.1)).hom
      (i.app_surjective U.1 U.2)
    exact hk
  refine ⟨hj.trans (i.ker_apply U).symm, hk.trans ((d ≫ i).ker_apply U).symm, hd, ?_⟩
  intro n
  have hz : Ideal.map (i.app U.1).hom (Ideal.map q J) = ⊥ := by
    apply le_bot_iff.mp
    apply Ideal.map_le_iff_le_comap.mpr
    rw [hj]
    intro a ha
    exact Ideal.mem_bot.mpr (RingHom.mem_ker.mp ha)
  rw [Ideal.map_sup, Ideal.map_sup, hz, sup_bot_eq, Ideal.map_pow, Ideal.map_pow, hd]

end Cartier473
