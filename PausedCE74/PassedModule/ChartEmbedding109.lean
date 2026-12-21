import OpenProduct67
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
noncomputable section
variable (S : Scheme.{0}) {m : ℕ} (j : Fin m)
local notation "P" => S ⨯ projective (Fin m)
local notation "π₁" => (prod.fst : P ⟶ S)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))
local notation "U" => (coordOpen j)
local notation "V" => (π₂ ⁻¹ᵁ U)

def chartEmbedding109 : S ⨯ (U).toScheme ⟶ P :=
  (chartOpenProduct67 S j).inv ≫ (V).ι

instance chartEmbedding109_open : IsOpenImmersion (chartEmbedding109 S j) := by
  unfold chartEmbedding109
  infer_instance

theorem chartEmbedding109_inverse :
    (chartOpenProduct67 S j).hom ≫ chartEmbedding109 S j = (V).ι := by
  unfold chartEmbedding109
  rw [Iso.hom_inv_id_assoc]

theorem chartEmbedding109_fst : chartEmbedding109 S j ≫ π₁ = prod.fst := by
  unfold chartEmbedding109
  rw [Category.assoc, ← chartOpenProduct67_fst S j, Iso.inv_hom_id_assoc]

theorem chartEmbedding109_snd :
    chartEmbedding109 S j ≫ π₂ = prod.snd ≫ (U).ι := by
  unfold chartEmbedding109
  rw [Category.assoc, (chartSquare67 S j).w, ← chartOpenProduct67_snd S j,
    ← Category.assoc, Iso.inv_hom_id_assoc]

theorem chartEmbedding109_top : ⊤ ≤ (chartEmbedding109 S j) ⁻¹ᵁ V := by
  intro x _
  exact ((chartOpenProduct67 S j).inv x).property

theorem chartEmbedding109_range : (chartEmbedding109 S j).opensRange = V := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((chartOpenProduct67 S j).inv y).property
  · intro hx
    let y : (V).toScheme := ⟨x, hx⟩
    refine ⟨(chartOpenProduct67 S j).hom y, ?_⟩
    change ((chartOpenProduct67 S j).hom ≫ chartEmbedding109 S j) y = x
    rw [chartEmbedding109_inverse]
    rfl

theorem chartInclusion109_range : (U).ι.opensRange = U := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem chartInclusion109_top : ⊤ ≤ (U).ι ⁻¹ᵁ U := by
  intro x _
  exact x.property
end
end Cartier473
