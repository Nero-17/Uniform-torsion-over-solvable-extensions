import Q473.Division.VarietyBound

/-! # A CM model over a fixed field and its actual geometric points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K] (H : Subgroup (Field.absoluteGaloisGroup K))

/-- The chosen algebraic closure is also an algebraic closure of the fixed field. -/
def fixedGeometricSpec : Over (Spec (.of (fixedField H))) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (fixedField H) (AlgebraicClosure K))))

def fixedSpecAction (s : H) : fixedGeometricSpec H ⟶ fixedGeometricSpec H :=
  Over.homMk (specAction (s : Field.absoluteGaloisGroup K)).left (by
    let σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s.val
    change Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (fixedField H) (AlgebraicClosure K))) =
      Spec.map (CommRingCat.ofHom (algebraMap (fixedField H) (AlgebraicClosure K)))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact (IntermediateField.mem_fixedField_iff H t.val).mp t.property σ s.property)

theorem fixedSpecAction_one : fixedSpecAction H 1 = 𝟙 _ := by
  ext1
  change (specAction (1 : Field.absoluteGaloisGroup K)).left = 𝟙 _
  rw [specAction_one] <;> rfl

theorem fixedSpecAction_mul (s t : H) :
    fixedSpecAction H (s*t) = fixedSpecAction H s ≫ fixedSpecAction H t := by
  ext1
  exact congrArg (fun z : geometricSpec K ⟶ geometricSpec K => z.left)
    (specAction_mul (s : Field.absoluteGaloisGroup K) (t : Field.absoluteGaloisGroup K))

variable (Y : AbelianVariety (fixedField H))

/-- The subgroup acting trivially on all geometric p-power torsion of Y. -/
def fixedModelKernel (p : ℕ) : Subgroup H where
  carrier := {s | ∀ (n : ℕ) (x : Y.sections (fixedGeometricSpec H)),
    p^(n+1) • x = 0 → Y.restrict (fixedSpecAction H s) x = x}
  one_mem' := by
    intro n x _
    rw [fixedSpecAction_one, Y.restrict_id]
  mul_mem' := by
    intro s t hs ht n x hx
    rw [fixedSpecAction_mul, Y.restrict_comp, ht n x hx, hs n x hx]
  inv_mem' := by
    intro s hs n x hx
    calc
      Y.restrict (fixedSpecAction H s⁻¹) x =
          Y.restrict (fixedSpecAction H (s⁻¹ * s)) x := by
        rw [fixedSpecAction_mul, Y.restrict_comp, hs n x hx]
      _ = x := by rw [inv_mul_cancel, fixedSpecAction_one, Y.restrict_id]

/-- An isogeny from a simple CM variety over the chosen algebraic closure. -/
def SimpleCMModel : Prop :=
  ∃ (B : AbelianVariety (AlgebraicClosure K))
    (i : B.sections (CMBasePoint (AlgebraicClosure K)) →+ Y.sections (fixedGeometricSpec H)),
    SimpleCM B ∧ B.dim = Y.dim ∧
    RepresentedHom B Y (Spec.map (CommRingCat.ofHom
      (algebraMap (fixedField H) (AlgebraicClosure K)))) i ∧
    Function.Surjective i ∧ Finite i.ker

theorem fixedModelKernel_eq {A : AbelianVariety K} (p : ℕ) (S : AddSubgroup A.Points)
    (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S)
    (j : Y.sections (fixedGeometricSpec H) ≃+ S)
    (hj : ∀ (s : H) x, (j (Y.restrict (fixedSpecAction H s) x) : A.Points) =
      (s : Field.absoluteGaloisGroup K) • (j x : A.Points)) :
    fixedModelKernel H Y p = divisionKernel (rangeLayerAction H S hS p) := by
  apply Subgroup.ext
  intro s
  constructor
  · intro hs
    unfold divisionKernel
    refine Subgroup.mem_iInf.mpr (fun n => MonoidHom.mem_ker.mpr ?_)
    apply Equiv.ext
    intro x
    let y : S := ⟨x.val, x.property.1⟩
    have hy : p^(n+1) • y = 0 := Subtype.ext x.property.2
    have hz : p^(n+1) • j.symm y = 0 := by
      rw [← map_nsmul, hy, map_zero]
    have hfix : Y.restrict (fixedSpecAction H s) (j.symm y) = j.symm y := hs n _ hz
    have heq := hj s (j.symm y)
    rw [hfix, j.apply_symm_apply] at heq
    exact Subtype.ext heq.symm
  · intro hs n x hx
    have hz : p^(n+1) • (j x : A.Points) = 0 := by
      have hy : p^(n+1) • j x = 0 := by rw [← map_nsmul, hx, map_zero]
      exact congrArg Subtype.val hy
    unfold divisionKernel at hs
    have hfix : rangeLayerAction H S hS p n s = 1 :=
      MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hs n)
    apply j.injective
    apply Subtype.ext
    rw [hj]
    exact congrArg (fun t : Equiv.Perm (rangeLayer S p n) =>
      (t ⟨(j x : A.Points), (j x).property, hz⟩).val) hfix

end Q473.Division
