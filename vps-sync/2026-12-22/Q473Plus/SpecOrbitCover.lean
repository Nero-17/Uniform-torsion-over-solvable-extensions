import Q473Plus.SpecQuotient
import Q473Plus.AffineOrbitCover
import Mathlib.AlgebraicGeometry.AffineScheme
open CategoryTheory AlgebraicGeometry
namespace Q473Plus
variable {G X Y k : Type} [Group G] [MulAction G X] [Field k] [Algebra ℚ k]
def SpecOrbitCover (G k : Type) [Group G] [MulAction G X] [Field k] (q : X → Y) : Prop :=
  ∀ y : Y, ∃ (U : Set Y) (_ : y ∈ U) (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
    (_ : Algebra.FiniteType ℚ R) (σ : G →* (R ≃ₐ[ℚ] R))
    (a : (q ⁻¹' U) ≃ (Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)))
    (b : U ≃ (Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (invariantAlgebra σ)))),
    (∀ x : ↥(q ⁻¹' U), b ⟨q x.val,x.property⟩ = a x ≫
      Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom)) ∧
    (∀ (x : ↥(q ⁻¹' U)) (g : G), ∃ h : q (g • x.val) ∈ U,
      a ⟨g • x.val,h⟩ = a x ≫ Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom))

theorem SpecOrbitCover.affineAux {q : X → Y}
    (e : ∀ (R : Type) [CommRing R] [Algebra ℚ R],
      (R →ₐ[ℚ] k) ≃ (Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)))
    (he : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (f : R →ₐ[ℚ] k),
      e R f = Spec.map (CommRingCat.ofHom f.toRingHom))
    (h : SpecOrbitCover G k q) : AffineOrbitCover G k q := by
  intro y
  obtain ⟨U,hy,R,rr,ar,ft,σ,a,b,hq,move⟩ := h y
  refine ⟨U,hy,R,rr,ar,ft,σ,a.trans (e R).symm,b.trans (e _).symm,?_,?_⟩
  · intro x r
    have ht : (e _).symm (b ⟨q x.val,x.property⟩) =
        ((e R).symm (a x)).comp (invariantAlgebra σ).val := by
      apply (e _).injective
      rw [Equiv.apply_symm_apply,hq,he]
      conv_lhs => lhs; rw [← (e R).apply_symm_apply (a x),he]
      rw [← Spec.map_comp]
      rfl
    exact DFunLike.congr_fun ht r
  · intro x g
    obtain ⟨hm,hg⟩ := move x g
    refine ⟨hm,?_⟩
    have ht : (e R).symm (a ⟨g • x.val,hm⟩) =
        ((e R).symm (a x)).comp (σ g⁻¹).toAlgHom := by
      apply (e R).injective
      rw [Equiv.apply_symm_apply,hg,he]
      conv_lhs => lhs; rw [← (e R).apply_symm_apply (a x),he]
      rw [← Spec.map_comp]
      rfl
    exact fun r => DFunLike.congr_fun ht r
end Q473Plus
namespace Q473Plus
variable {G X Y k : Type} [Group G] [MulAction G X] [Field k] [Algebra ℚ k]
theorem SpecOrbitCover.affine {q : X → Y} (h : SpecOrbitCover G k q) : AffineOrbitCover G k q :=
  affineAux (fun R _ _ => specPointEquiv R k) (fun R _ _ f => specPointEquiv_apply R k f) h
end Q473Plus
