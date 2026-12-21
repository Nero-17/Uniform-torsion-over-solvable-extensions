import JoinStandard26

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₁" => (prod.fst : P ⟶ S)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem fst_appLE67 (j : Fin m) :
    (π₁).appLE ⊤ (π₂ ⁻¹ᵁ coordOpen j) (by simp) =
      CommRingCat.ofHom (ambientCoeff26 (S := S) j) := by
  rfl

theorem snd_appLE67 (j : Fin m) :
    (π₂).appLE (coordOpen j) (π₂ ⁻¹ᵁ coordOpen j) le_rfl =
      (π₂).app (coordOpen j) := by
  simp [Scheme.Hom.appLE]

theorem snd_coord67 (j k : Fin m) :
    ((π₂).appLE (coordOpen j) (π₂ ⁻¹ᵁ coordOpen j) le_rfl).hom
      (coordRatio k j) = linear07_coord S j k := by
  rw [snd_appLE67]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem fst_restrict67 {Y : Scheme.{0}} (j : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) :
    CommRingCat.ofHom (ambientCoeff26 (S := S) j) ≫
      u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu = (u ≫ π₁).appTop := by
  change ((π₁).appTop ≫ (P).presheaf.map
    (homOfLE (show π₂ ⁻¹ᵁ coordOpen j ≤ ⊤ from le_top)).op) ≫ _ = _
  rw [Category.assoc]
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop, ← Functor.map_comp]
  have eq_id : ∀ f : Opposite.op (⊤ : Y.Opens) ⟶ Opposite.op (⊤ : Y.Opens),
      f = 𝟙 _ := fun _ => Subsingleton.elim _ _
  rw [eq_id (_ ≫ _)]
  erw [Y.presheaf.map_id, Category.comp_id] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem snd_restrict67 {Y : Scheme.{0}} (j : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) :
    (π₂).app (coordOpen j) ≫ u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu =
      (u ≫ π₂).appLE (coordOpen j) ⊤ hu := by
  simp [Scheme.Hom.appLE, Scheme.Hom.comp_app, Category.assoc]

theorem snd_restrict_coord67 {Y : Scheme.{0}} (j k : Fin m) (u : Y ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) :
    (u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu).hom (linear07_coord S j k) =
      ((u ≫ π₂).appLE (coordOpen j) ⊤ hu).hom (coordRatio k j) := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (snd_restrict67 j u hu)) (coordRatio k j)

end Cartier473
