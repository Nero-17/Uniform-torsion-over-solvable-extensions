import Q473.Division.FixedModel
import Q473.Division.GaloisPairing

/-! # Transport of a pairing from a model over a fixed field -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K]

/-- The pairing only has to be equivariant on the chosen torsion layer.
Its values there must include every p-th root of unity. -/
def FixedModelPairing (H : Subgroup (Field.absoluteGaloisGroup K))
    (Y : AbelianVariety (fixedField H)) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (e : Y.sections (fixedGeometricSpec H) →
      Y.sections (fixedGeometricSpec H) → AlgebraicClosure K),
    (∀ ζ : AlgebraicClosure K, ζ ^ p = 1 →
      ∃ x y : Y.sections (fixedGeometricSpec H),
        p^(m+1) • x = 0 ∧ p^(m+1) • y = 0 ∧ e x y = ζ) ∧
    ∀ (s : H) (x y : Y.sections (fixedGeometricSpec H)),
      p^(m+1) • x = 0 → p^(m+1) • y = 0 →
      e (Y.restrict (fixedSpecAction H s) x) (Y.restrict (fixedSpecAction H s) y) =
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from s.val) (e x y)

variable {A : AbelianVariety K} {H : Subgroup (Field.absoluteGaloisGroup K)}
  {Y : AbelianVariety (fixedField H)} {p : ℕ}

/-- Pull the pairing back along the inverse of the identification on geometric points. -/
theorem FixedModelPairing.transport (hpair : FixedModelPairing H Y p)
    (S : AddSubgroup A.Points) (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S)
    (j : Y.sections (fixedGeometricSpec H) ≃+ S)
    (hj : ∀ (s : H) x, (j (Y.restrict (fixedSpecAction H s) x) : A.Points) =
      (s : Field.absoluteGaloisGroup K) • (j x : A.Points)) :
    HasPrimeEquivariantPairing H.subtype (rangeLayerAction H S hS p) p := by
  obtain ⟨m, e, hroots, hequiv⟩ := hpair
  let pull : rangeLayer S p m → Y.sections (fixedGeometricSpec H) :=
    fun x => j.symm ⟨x.val, x.property.1⟩
  have htorsion (x : rangeLayer S p m) : p^(m+1) • pull x = 0 := by
    have hz : p^(m+1) • (⟨x.val, x.property.1⟩ : S) = 0 := Subtype.ext x.property.2
    unfold pull
    rw [← map_nsmul, hz, map_zero]
  have hpreimage (x : Y.sections (fixedGeometricSpec H)) (hx : p^(m+1) • x = 0) :
      ∃ y : rangeLayer S p m, pull y = x := by
    have hz : p^(m+1) • j x = 0 := by rw [← map_nsmul, hx, map_zero]
    exact ⟨⟨(j x : A.Points), (j x).property, congrArg Subtype.val hz⟩, j.symm_apply_apply x⟩
  have haction (s : H) (x : rangeLayer S p m) :
      pull (rangeLayerAction H S hS p m s x) =
        Y.restrict (fixedSpecAction H s) (pull x) := by
    apply j.injective
    apply Subtype.ext
    rw [hj]
    simp only [pull, j.apply_symm_apply, rangeLayerAction_apply]
  refine ⟨m, fun x y => e (pull x) (pull y), ?_, ?_⟩
  · intro ζ hζ
    obtain ⟨x, y, hx, hy, hxy⟩ := hroots ζ hζ
    obtain ⟨a, rfl⟩ := hpreimage x hx
    obtain ⟨b, rfl⟩ := hpreimage y hy
    exact ⟨a, b, hxy⟩
  · intro s x y
    exact (congrArg₂ e (haction s x) (haction s y)).trans
      (hequiv s (pull x) (pull y) (htorsion x) (htorsion y))

end Q473.Division
