import Mathlib

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem cartier473_ker_test (H : Y.IdealSheafData) (V : Y.affineOpens)
    {R : CommRingCat.{u}} (φ : Γ(Y, V) ⟶ R) :
    H ≤ (Spec.map φ ≫ V.2.fromSpec).ker ↔ H.ideal V ≤ RingHom.ker φ.hom := by
  constructor
  · intro h s hs
    have e := RingHom.mem_ker.mp
      ((Spec.map φ ≫ V.2.fromSpec).ideal_ker_le V (h V hs))
    simp only [Hom.comp_app, IsAffineOpen.fromSpec_app_self, eqToHom_op,
      Category.assoc, Hom.naturality,
      TopologicalSpace.Opens.map_top, ← ΓSpecIso_inv_naturality_assoc] at e
    rw [RingHom.mem_ker]
    simp only [CommRingCat.comp_apply] at e
    have cancel {A B : CommRingCat.{u}} (g : A ⟶ B) [IsIso g] {a : A}
        (ha : g.hom a = 0) : a = 0 := by
      exact (ConcreteCategory.bijective_of_isIso g).1 (ha.trans (map_zero g.hom).symm)
    have e' := cancel _ e
    exact cancel (ΓSpecIso R).inv e'
  · intro h
    let ψ := CommRingCat.ofHom (Ideal.Quotient.lift (H.ideal V) φ.hom h)
    have e : CommRingCat.ofHom (Ideal.Quotient.mk (H.ideal V)) ≫ ψ = φ := rfl
    have a := (H.subschemeCover.f V).le_ker_comp H.subschemeι
    rw [ker_subschemeι, subschemeCover_map_subschemeι, glueDataObjι_ι] at a
    have b := a.trans ((Spec.map ψ).le_ker_comp _)
    rw [← Spec.map_comp_assoc, e] at b
    exact b

set_option backward.isDefEq.respectTransparency false in
theorem cartier473_pull (H : Y.IdealSheafData) (f : X ⟶ Y)
    (V : Y.affineOpens) (U : X.affineOpens) (h : U.1 ≤ f ⁻¹ᵁ V.1) :
    (H.comap f).ideal U = Ideal.map (f.appLE V.1 U.1 h).hom (H.ideal V) := by
  apply le_antisymm_iff.mpr
  suffices e : ∀ J : Ideal Γ(X, U), (H.comap f).ideal U ≤ J ↔
      Ideal.map (f.appLE V.1 U.1 h).hom (H.ideal V) ≤ J from
    ⟨(e _).mpr le_rfl, (e _).mp le_rfl⟩
  intro J
  let q := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have eq : RingHom.ker q.hom = J := Ideal.mk_ker
  conv => lhs; rhs; rw [← eq]
  rw [← cartier473_ker_test, ← le_map_iff_comap_le, map_ker, Category.assoc,
    ← V.2.SpecMap_appLE_fromSpec f U.2 h, ← Spec.map_comp_assoc,
    cartier473_ker_test, CommRingCat.hom_comp, ← RingHom.comap_ker,
    eq, Ideal.map_le_iff_le_comap]

theorem cartier473_pull_span (H : Y.IdealSheafData) (f : X ⟶ Y)
    (V : Y.affineOpens) (U : X.affineOpens) (h : U.1 ≤ f ⁻¹ᵁ V.1)
    (s : Γ(Y, V)) (hs : H.ideal V = Ideal.span {s}) :
    (H.comap f).ideal U = Ideal.span {(f.appLE V.1 U.1 h).hom s} := by
  rw [H.cartier473_pull f V U h, hs, Ideal.map_span, Set.image_singleton]

end AlgebraicGeometry.Scheme.IdealSheafData

