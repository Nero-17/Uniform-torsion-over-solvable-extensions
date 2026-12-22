import Q473Plus.SpecQuotient
open AlgebraicGeometry CategoryTheory
namespace Q473Plus
variable {J G k : Type} [Group G] [Field k] [Algebra ℚ k]
variable {R : J → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    {σ : ∀ i, G →* (R i ≃ₐ[ℚ] R i)}
theorem atlas_projection {S : Scheme} (chart : ∀ i, Spec (CommRingCat.of (R i)) ⟶ S)
    (change : G → (S ⟶ S))
    (compatible : ∀ i u, Spec.map (CommRingCat.ofHom (σ i u).toRingEquiv.toRingHom) ≫
      chart i = chart i ≫ change u)
    {i j : J} (v : R j →ₐ[ℚ] k) (u : G) (h : i = j)
    {B : Type} [CommRing B] (f : R i →+* B) (y : B →+* k)
    (e : ∀ r, y (f r) = v (h ▸ σ i u r)) :
    Spec.map (CommRingCat.ofHom y) ≫ Spec.map (CommRingCat.ofHom f) ≫ chart i =
      (specPointEquiv _ _ v ≫ chart j) ≫ change u := by
  subst i
  rw [Category.assoc,← compatible,← Category.assoc,← Category.assoc,
    specPointEquiv_apply,← Spec.map_comp,← Spec.map_comp]
  exact congrArg (fun z => Spec.map z ≫ chart j) (CommRingCat.hom_ext (RingHom.ext e))
end Q473Plus
