import Q473.CountBridge.PointPiece
import Q473.CountBridge.IntegralImage

/-! # Reduction to the generic open of a dominant morphism of integral schemes -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473.CountBridge

universe u

/-- One nonempty open part of one integral source. The open in the base
may be chosen inside any prescribed nonempty open. -/
def IntegralOpenInput (k : Type u) [Field k] : Prop :=
  ∀ (T S : Scheme.{u}) (t : T ⟶ S) (s : S ⟶ ptSpec k),
    IsIntegral T → IsIntegral S → IsDominant t →
    LocallyOfFiniteType t → QuasiCompact t → LocallyOfFiniteType s → QuasiCompact s →
    ∀ V : Set S, IsOpen V → V.Nonempty →
    ∃ (U B A : Scheme.{u}) (j : U ⟶ T) (a : A ⟶ S) (π : B ⟶ A) (x : U ⟶ B),
      Nonempty U ∧ IsOpenImmersion j ∧ IsOpenImmersion a ∧ Set.range a ⊆ V ∧
      IsAffine A ∧ AlgebraicGeometry.IsFinite π ∧ j ≫ t = x ≫ π ≫ a ∧
      (AlgebraicGeometry.IsFinite x ∨ ∃ e : ℕ, 0 < e ∧ SmoothOfRelativeDimension e x ∧
        GeometricallyIrreducible x ∧ IsAffine U ∧ Smooth (π ≫ a ≫ s) ∧ IrreducibleSpace B)

variable {k : Type u} [Field k]

private theorem point_in_open_of_image {X : Scheme.{u}} (η : X)
    {T : Scheme.{u}} [Nonempty T] (j : T ⟶ (X.fromSpecResidueField η).image)
    [IsOpenImmersion j] :
    η ∈ Set.range (j ≫ (X.fromSpecResidueField η).imageι) := by
  let ν := X.fromSpecResidueField η
  have ho : IsOpen (Set.range j) := j.isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨t, he⟩, w, hw⟩ :=
    dense_iff_inter_open.mp ν.toImage.denseRange (Set.range j) ho (Set.range_nonempty j)
  refine ⟨t, ?_⟩
  change ν.imageι (j t) = η
  rw [he, ← hw, ← Scheme.Hom.comp_apply, ν.toImage_imageι, Scheme.fromSpecResidueField_apply]

private theorem base_open {P : Problem k} [QuasiCompact P.x] {η : P.X}
    (hp : P.x η ∈ P.parameters)
    (hpar : IsOpen P.parameters ∨ IsClosed P.parameters) :
    let p := (P.X.fromSpecResidueField η).imageι ≫ P.x
    ∃ V : Set p.image, IsOpen V ∧ V.Nonempty ∧ ∀ v ∈ V, p.imageι v ∈ P.parameters := by
  let ν := P.X.fromSpecResidueField η
  let p := ν.imageι ≫ P.x
  have : IsIntegral ν.image := integral_schematic_image ν
  have : QuasiCompact p := by unfold p; infer_instance
  have : IsIntegral p.image := integral_schematic_image p
  change ∃ V : Set p.image, IsOpen V ∧ V.Nonempty ∧ ∀ v ∈ V, p.imageι v ∈ P.parameters
  have eq : ν.toImage ≫ p.toImage ≫ p.imageι = ν ≫ P.x := by
    rw [p.toImage_imageι]
    change ν.toImage ≫ ν.imageι ≫ P.x = _
    rw [← Category.assoc, ν.toImage_imageι]
  have hd : Dense (Set.range (ν.toImage ≫ p.toImage)) :=
    (ν.toImage ≫ p.toImage).denseRange
  have hsub : Set.range (ν.toImage ≫ p.toImage) ⊆ p.imageι ⁻¹' P.parameters := by
    rintro _ ⟨z,rfl⟩
    change ((ν.toImage ≫ p.toImage) ≫ p.imageι) z ∈ P.parameters
    rw [Category.assoc, eq, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hp
  rcases hpar with ho | hc
  · exact ⟨_, ho.preimage p.imageι.continuous, (Set.range_nonempty _).mono hsub, fun _ h => h⟩
  · exact ⟨Set.univ, isOpen_univ, Set.univ_nonempty, fun v _ =>
      closure_minimal hsub (hc.preimage p.imageι.continuous) (hd v)⟩

theorem IntegralOpenInput.points (input : IntegralOpenInput k) : PointPieceInput k := by
  intro P hβ hβq hx hxq hpar hl η hη hp
  let ν := P.X.fromSpecResidueField η
  have hT : IsIntegral ν.image := integral_schematic_image ν
  let p := ν.imageι ≫ P.x
  have hS : IsIntegral p.image := integral_schematic_image p
  have hft : LocallyOfFiniteType (p.toImage ≫ p.imageι) := by
    rw [p.toImage_imageι]
    unfold p
    infer_instance
  have hqc : QuasiCompact (p.toImage ≫ p.imageι) := by
    rw [p.toImage_imageι]
    unfold p
    infer_instance
  obtain ⟨V, ho, hn, hV⟩ := base_open hp hpar
  obtain ⟨U, B, A, j, a, π, x, hu, hj, ha, hsub, hA, hπ, hjt, hm⟩ :=
    input ν.image p.image p.toImage (p.imageι ≫ P.β) hT hS inferInstance
      (locallyOfFiniteType_of_comp _ p.imageι) (QuasiCompact.of_comp _ p.imageι)
      inferInstance inferInstance V ho hn
  have hjp : (j ≫ ν.imageι) ≫ P.x = x ≫ π ≫ a ≫ p.imageι := by
    rw [Category.assoc]
    change j ≫ p = _
    have he := congrArg (fun f : U ⟶ p.image => f ≫ p.imageι) hjt
    simpa only [Category.assoc, p.toImage_imageι] using he
  have hsrc : Set.range (j ≫ ν.imageι) ⊆ P.locus := by
    have hr : Set.range ν.imageι = closure {η} := by
      rw [ν.ker.range_subschemeι, ν.support_ker, Scheme.range_fromSpecResidueField]
    rintro _ ⟨u,rfl⟩
    apply closure_minimal (Set.singleton_subset_iff.mpr hη) hl
    rw [← hr]
    exact ⟨j u,rfl⟩
  have hbase : Set.range (a ≫ p.imageι) ⊆ P.parameters := by
    rintro _ ⟨z,rfl⟩
    exact hV (a z) (hsub ⟨z,rfl⟩)
  let Q : RankFreePiece P :=
    { A := A
      B := B
      X := U
      affine := hA
      π := π
      finite := hπ
      x := x
      j := j ≫ ν.imageι
      a := a ≫ p.imageι
      sourceImm := inferInstance
      baseImm := inferInstance
      liftsOver := hjp
      sourceRange := hsrc
      baseRange := hbase
      model := by
        rcases hm with hf | ⟨e, he, hs, hg, hu', hb, hi⟩
        · exact .inl hf
        · exact .inr ⟨e, he, SmoothOfRelativeDimension.smooth e x, hs, hg, hu',
            by rw [Category.assoc a]; exact hb, hi⟩ }
  exact ⟨Q, point_in_open_of_image η j, (j ≫ ν.imageι).isLocallyClosed_range,
    (a ≫ p.imageι).isLocallyClosed_range⟩

theorem IntegralOpenInput.splitting (input : IntegralOpenInput k) : GeometricSplitting k :=
  input.points.splitting

end Q473.CountBridge
