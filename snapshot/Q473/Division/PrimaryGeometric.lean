import Q473.DepthBridge.GeometricDimension
import Q473.DepthBridge.ChangeEnds
import Q473.Variety.ClosureChange
import Q473.Variety.Analytic
import Q473.Division.PrimaryExample
import Q473.Division.DivisionFields
import Q473.Fields.Correspondence
import Q473.Variety.Exact
import Q473.Variety.FieldStatements

/-! The primary torsion example on actual points over the solvable closure. -/

noncomputable section
namespace Q473.Division
open Q473.Variety Q473.Main Q473.Fields

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (p : ℕ) [Fact p.Prime]

@[instance_reducible] private def divisionAction (m : ℕ) :
    DistribMulAction (Gal K) ↥(division A.Points m) where
  smul g x := ⟨g • x.val, by
    change m • (g • x.val) = 0
    rw [smul_comm m g, show m • x.val = 0 from x.property, smul_zero]⟩
  one_smul x := Subtype.ext (one_smul (Gal K) x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (show g • (0 : A.Points) = 0 from smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

private theorem primary_descent (x : A.Points) (h : ℕ)
    (hx : ∀ g ∈ Subgroup.derivedSeries (Gal K) h, g • x = x) :
    x ∈ (A.toGeometric (solvableClosure K)).range := by
  have he : x ∈ (A.toGeometric (solvableLayer K h)).range := by
    rw [solvableLayer_eq_fixedField_derived]
    exact (A.mem_range_toGeometric_fixedField_iff _ x).mpr hx
  exact (A.mem_range_toGeometric_iff _ x).mpr fun σ hσ =>
    (A.mem_range_toGeometric_iff _ x).mp he σ
      (IntermediateField.fixingSubgroup_le (solvableLayer_le_solvableClosure K h) hσ)

/-- Once the first layer is rational, every geometric point in every
higher layer descends to an actual point over the solvable closure.
The derived length used for descent can depend on the layer. -/
theorem primary_geometric_points
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (hfix : ∀ g : Gal K, ∀ x : A.Points, p • x = 0 → g • x = x)
    (n : ℕ) (x : A.Points) (hx : p ^ (n + 1) • x = 0) :
    x ∈ (A.toGeometric (solvableClosure K)).range := by
  let := divisionAction A (p ^ (n+1))
  let := (A.division_card_eq ι e (p ^ (n+1)) (pow_pos (Fact.out : p.Prime).pos _)).1
  have hexp (y : ↥(division A.Points (p ^ (n+1)))) : p ^ (n+1) • y = 0 :=
    Subtype.ext y.property
  have hfirst (g : Gal K) (y : ↥(division A.Points (p ^ (n+1)))) (hy : p • y = 0) :
      g • y = y := Subtype.ext (hfix g y.val (congrArg Subtype.val hy))
  obtain ⟨h, hh⟩ := exists_derivedSeries_fixes_primary_layer hexp hfirst
  exact primary_descent A x h fun g hg => congrArg Subtype.val (hh g hg ⟨x, hx⟩)

omit [NumberField K] in
private theorem high_order_layer (hg : 0 < A.dim)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (n : ℕ) :
    ∃ y : ↥(division A.Points (p ^ (n+1))), p ^ n • y ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  let E := A.divisionEquiv ι e (p ^ (n+1)) (pow_pos hp.pos _)
  refine ⟨E.symm (fun _ => 1), fun hy => ?_⟩
  have hz := congrArg E hy
  rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at hz
  have hi : p ^ n • (1 : ZMod (p ^ (n+1))) = 0 :=
    congrFun hz ⟨0, Nat.mul_pos (by decide) hg⟩
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hi
  exact (not_le_of_gt (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n)))
    (Nat.le_of_dvd (pow_pos hp.pos n) hi)

/-- The entire division tower lies in the solvable closure. Its actual
field-valued primary torsion is infinite in positive dimension. -/
theorem infinite_primary_field_points (hg : 0 < A.dim)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (hfix : ∀ g : Gal K, ∀ x : A.Points, p • x = 0 → g • x = x) :
    divisionField A p ≤ solvableClosure K ∧
      {x : A.fieldPoints (solvableClosure K) | ∃ k : ℕ, p ^ k • x = 0}.Infinite := by
  let : ∀ n : ℕ, DistribMulAction (Gal K) ↥(division A.Points (p ^ (n+1))) :=
    fun n => divisionAction A (p ^ (n+1))
  let : ∀ n : ℕ, Finite ↥(division A.Points (p ^ (n+1))) :=
    fun n => (A.division_card_eq ι e (p ^ (n+1)) (pow_pos (Fact.out : p.Prime).pos _)).1
  have hfin (n : ℕ) : Finite (geomLayer A.Points p n) :=
    (A.division_card_eq ι e (p ^ (n+1)) (pow_pos (Fact.out : p.Prime).pos _)).1
  refine ⟨(divisionField_le_iff A p hfin _).mpr (primary_geometric_points A p ι e hfix), ?_⟩
  have h := infinite_primary_torsion_of_derived_descent
    (G := Gal K) (p := p) (T := fun n => ↥(division A.Points (p ^ (n+1))))
    (fun n => (division A.Points (p ^ (n+1))).subtype)
    (fun _ => Subtype.val_injective) (fun _ _ _ => rfl)
    (fun _ y => Subtype.ext y.property)
    (fun _ g y hy => Subtype.ext (hfix g y.val (congrArg Subtype.val hy)))
    (high_order_layer A p hg ι e)
    (fun x => x ∈ (A.toGeometric (solvableClosure K)).range) (primary_descent A)
  intro hfinite
  apply h
  apply (hfinite.image (A.toGeometric (solvableClosure K))).subset
  rintro _ ⟨⟨k, hx⟩, y, rfl⟩
  refine ⟨y, ⟨k, A.toGeometric_injective _ ?_⟩, rfl⟩
  rw [map_nsmul, hx, map_zero]

/-- The first division field is finite, and all geometric p-torsion points
are rational over this one extension of the initial number field. -/
theorem finite_first_division_field
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle)) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      ∀ x : A.Points, p • x = 0 → x ∈ (A.toGeometric F).range := by
  let : Finite (geomLayer A.Points p 0) :=
    (A.division_card_eq ι e (p ^ (0+1)) (pow_pos (Fact.out : p.Prime).pos _)).1
  let H := (torsionAction A p 0).ker
  have hc : IsClosed (H : Set (Gal K)) :=
    geomLayerAction_ker_isClosed (Gal K) A.Points p 0 A.point_stabilizer_isOpen
  have hi : H.FiniteIndex := by
    unfold H
    infer_instance
  refine ⟨IntermediateField.fixedField H, finiteDimensional_fixedField_of_finiteIndex H hc hi,
    fun x hx => (A.mem_range_toGeometric_fixedField_iff H x).mpr ?_⟩
  intro g hg
  have hg' : torsionAction A p 0 g = 1 := MonoidHom.mem_ker.mp hg
  exact congrArg (fun s : Equiv.Perm (geomLayer A.Points p 0) =>
    (s ⟨x, by simpa using hx⟩).val) hg'

open CategoryTheory AlgebraicGeometry Q473.DepthBridge

/-- Starting from the original variety, enlarge the base once by a finite
extension. The pullback has all its primary torsion over the solvable
closure of the new field, including points of arbitrarily high order. -/
theorem infinite_primary_after_finite_extension (hg : 0 < A.dim)
    (comparison : ∀ {L : Type} [Field L] [NumberField L] (X : AbelianVariety L),
      AnalyticUniformisation X) :
    ∃ (F : IntermediateField K (AlgebraicClosure K)) (B : PullbackModel A (baseSpecMap F)),
      FiniteDimensional K F ∧ B.variety.dim = A.dim ∧
      (∀ x : A.Points, p • x = 0 → x ∈ (A.toGeometric F).range) ∧
      (∀ (n : ℕ) (x : B.variety.Points), p ^ (n+1) • x = 0 →
        x ∈ (B.variety.toGeometric (solvableClosure ↥F)).range) ∧
      {x : B.variety.fieldPoints (solvableClosure ↥F) | ∃ k : ℕ, p ^ k • x = 0}.Infinite := by
  obtain ⟨ι, e, _⟩ := comparison A
  obtain ⟨F, hF, hfirst⟩ := finite_first_division_field A p ι e
  let : NumberField F := NumberField.of_module_finite K F
  have hi : IsIntegralHom (baseSpecMap F) := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K F)))
    apply IsIntegralHom.SpecMap_iff.mpr
    change (algebraMap K F).IsIntegral
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hs : Surjective (baseSpecMap F) := by
    refine ⟨fun y => ⟨(show PrimeSpectrum F from ⟨⊥, inferInstance⟩), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum K) _ _
  obtain ⟨B, hd⟩ := @exists_integral_pullback K ↥F _ _ A (baseSpecMap F) hi hs
  let c : geometricSpec K ≅ (Over.map (baseSpecMap F)).obj (geometricSpec ↥F) := closureIso F
  have hfix (σ : Gal ↥F) (x : B.variety.Points) (hx : p • x = 0) : σ • x = x := by
    obtain ⟨τ, hτ, he⟩ := closureIso_action F σ
    have he' : c.hom ≫ (Over.map (baseSpecMap F)).map (specAction σ) =
        specAction (show Gal K from τ) ≫ c.hom := he
    have hpt := (A.mem_range_toGeometric_iff F _).mp
      (hfirst (B.geometricPoints c x) (by rw [← map_nsmul, hx, map_zero])) τ hτ
    apply (B.geometricPoints c).injective
    refine Eq.trans ?_ hpt
    change A.restrict c.hom
      (B.eval _ (B.variety.restrict (specAction σ) x)) =
        A.restrict (specAction (show Gal K from τ)) (A.restrict c.hom (B.eval _ x))
    rw [B.natural, ← A.restrict_comp, ← A.restrict_comp, he']
  obtain ⟨j, t, _⟩ := comparison B.variety
  exact ⟨F, B, hF, hd, hfirst, primary_geometric_points B.variety p j t hfix,
    (infinite_primary_field_points B.variety p (by rw [hd]; exact hg) j t hfix).2⟩

end Q473.Division
