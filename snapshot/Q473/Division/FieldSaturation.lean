import Q473.Division.FixedImage

/-! Exact saturation of the geometric image by the fixed-field orbits. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {B : AbelianVariety (AlgebraicClosure K)}
    {f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points}

theorem exists_field_factor (F : IntermediateField K (AlgebraicClosure K))
    (hrep : RepresentedHom B A (geometricSpec K).hom f) :
    ∃ u : B.obj.left ⟶ fieldAmbient F A,
      u ≫ pullback.snd _ _ = B.obj.hom ≫ (fieldTest F).hom ∧
      ∀ x, pointOver F A (f x) = (show CMBasePoint _ ⟶ B.obj from x).left ≫ u := by
  obtain ⟨v, hv, hpt⟩ := hrep
  have he : v ≫ A.obj.hom = (B.obj.hom ≫ (fieldTest F).hom) ≫ baseSpecMap F := by
    rw [Category.assoc, fieldTest_over, hv]
  refine ⟨pullback.lift v _ he, pullback.lift_snd _ _ _, ?_⟩
  intro x
  apply pullback.hom_ext
  · rw [pointOver_fst, Category.assoc, pullback.lift_fst]
    exact hpt x
  · have hx : (show CMBasePoint _ ⟶ B.obj from x).left ≫ B.obj.hom = 𝟙 _ :=
      (show CMBasePoint _ ⟶ B.obj from x).w
    rw [pointOver_snd, Category.assoc, pullback.lift_snd,
      ← Category.assoc, hx]
    exact (Category.id_comp (fieldTest F).hom).symm

/-- Stability for each group element implies equality with every translate. -/
theorem stable_translate_eq {H : Subgroup (Field.absoluteGaloisGroup K)}
    (hs : ∀ s ∈ H, ∀ y ∈ f.range, s • y ∈ f.range)
    (s : Field.absoluteGaloisGroup K) (h : s ∈ H) :
    (fun x : A.Points => s • x) '' (f.range : Set A.Points) = f.range := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hs s h x hx
  · intro y hy
    exact ⟨s⁻¹ • y, hs s⁻¹ (H.inv_mem h) y hy, smul_inv_smul s y⟩

theorem field_saturation {H : Subgroup (Field.absoluteGaloisGroup K)}
    (hc : IsClosed (H : Set (Field.absoluteGaloisGroup K)))
    (hs : ∀ s ∈ H, ∀ y ∈ f.range, s • y ∈ f.range)
    {u : B.obj.left ⟶ fieldAmbient (fixedField H) A}
    (hpt : ∀ x, pointOver (fixedField H) A (f x) =
      (show CMBasePoint _ ⟶ B.obj from x).left ≫ u)
    (y : A.Points) :
    supportOver (fixedField H) A y ∈ Set.range u ↔ y ∈ f.range := by
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := exists_closed_preimage (B := B) (u := u) hy
    have he : supportOver (fixedField H) A (f x) = supportOver (fixedField H) A y := by
      unfold supportOver
      rw [hpt]
      exact hx
    obtain ⟨s, hfix, heq⟩ := same_support_conjugate he
    have hmem : s ∈ H :=
      (fixingSubgroup_fixedField_of_isClosed (K := K) (L := AlgebraicClosure K) H hc).le hfix
    have htrans : y ∈ (fun z : A.Points => s • z) '' (f.range : Set A.Points) :=
      ⟨f x, ⟨x, rfl⟩, heq⟩
    rwa [stable_translate_eq hs s hmem] at htrans
  · rintro ⟨x, rfl⟩
    unfold supportOver
    rw [hpt]
    exact ⟨_, rfl⟩

end Q473.Division

