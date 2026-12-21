import Legendre473LocalPairFieldMorphism

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev refinedFieldSource := fieldTarget ⨯ fieldTarget
theorem refined_field_morphism
    (charts : Bool × Bool → refinedFieldSource.left.Opens)
    (cover : (⨆ b, charts b) = ⊤)
    (I : Bool × Bool → Type)
    (U : ∀ b, I b → refinedFieldSource.left.Opens)
    (refineCover : ∀ b, charts b ≤ ⨆ i, U b i)
    (f : ∀ b i, Over.mk ((U b i).ι ≫ refinedFieldSource.hom) ⟶ fieldTarget)
    (eval : ∀ b i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U b i).toScheme),
      a ≫ (U b i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ (f b i).left =
        (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃ plus : refinedFieldSource ⟶ fieldTarget,
      (∀ b i, (U b i).ι ≫ plus.left = (f b i).left) ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L] (p q : Option (FinitePoint L)),
        prod.lift (fieldPoint p) (fieldPoint q) ≫ plus =
          fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q)) := by
  let V : (Σ b, I b) → refinedFieldSource.left.Opens := fun j => U j.1 j.2
  have hV : (⨆ j, V j) = ⊤ := by
    apply top_unique
    rw [← cover]
    refine iSup_le fun b => (refineCover b).trans ?_
    exact iSup_le fun i => le_iSup V ⟨b, i⟩
  obtain ⟨plus, hr, ha⟩ := local_pair_field_morphism V hV
    (fun j => f j.1 j.2) (fun j => eval j.1 j.2)
  exact ⟨plus, fun b i => hr ⟨b, i⟩, ha⟩

end Q473.Legendre473
