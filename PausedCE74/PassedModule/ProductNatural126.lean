import ProductRestriction120
open CategoryTheory AlgebraicGeometry
namespace Cartier473
variable {X Y : Scheme.{0}}

noncomputable def restrictInverse126 (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) :
    Γ(X, f ⁻¹ᵁ U) ⟶ Γ(X, f ⁻¹ᵁ V) :=
  X.presheaf.map (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => h hx)).op

theorem fullInverse126 (f : X ⟶ Y) (U : Y.Opens) :
    f.appLE U (f ⁻¹ᵁ U) le_rfl = f.app U := by
  change f.app U ≫ X.presheaf.map (𝟙 (Opposite.op (f ⁻¹ᵁ U))) = f.app U
  rw [X.presheaf.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem productNatural126 (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) :
    f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ restrictInverse126 f h =
      Y.presheaf.map (homOfLE h).op ≫ f.appLE V (f ⁻¹ᵁ V) le_rfl := by
  rw [fullInverse126, fullInverse126]
  unfold restrictInverse126
  first
  | exact (f.naturality (homOfLE h).op).symm
  | exact f.naturality (homOfLE h).op
  | rw [Scheme.Hom.naturality]
  | rw [← Scheme.Hom.naturality]

theorem commutePower126 {A A' B B' : CommRingCat.{0}}
    (t : A ⟶ B) (t' : A' ⟶ B') (r : A ⟶ A') (s : B ⟶ B')
    (e : t ≫ s = r ≫ t') (J : Ideal A) (n : ℕ) :
    Ideal.map s.hom ((Ideal.map t.hom J) ^ n) =
      Ideal.map t'.hom ((Ideal.map r.hom J) ^ n) := by
  have eq : s.hom.comp t.hom = t'.hom.comp r.hom := congrArg CommRingCat.Hom.hom e
  rw [Ideal.map_pow, Ideal.map_pow, Ideal.map_map, Ideal.map_map, eq]
end Cartier473
