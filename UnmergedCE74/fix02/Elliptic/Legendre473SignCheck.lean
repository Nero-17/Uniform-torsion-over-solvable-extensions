import Legendre473SignField
import Legendre473InfinityOrigin

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.Legendre473
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)

theorem sign_zero_field (L : Type) [Field L] [Algebra ℚ L] :
    (pairOperations plus signOver infinityOrigin).zero (fieldSource L) =
      fieldPoint (K := L) none := by
  apply Over.OverMorphism.ext
  rw [pair_zero_at_infinity]
  change Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) ≫
    Spec.map (CommRingCat.ofHom (infinityEval ℚ).toRingHom) ≫ legendreInr =
    Spec.map (CommRingCat.ofHom (infinityEval L).toRingHom) ≫ legendreInr
  rw [← Category.assoc, ← Spec.map_comp]
  have h : (Algebra.ofId ℚ L).comp (infinityEval ℚ) = infinityEval L := by
    apply infinityEval_unique
    simp [infinityEval]
  apply congrArg (fun u => u ≫ legendreInr)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun z => DFunLike.congr_fun h z

theorem sign_field_check
    (model : ∀ (L : Type) [Field L] [Algebra ℚ L],
      ∃ (G : Type) (inst : AddCommGroup G) (e : Option (FinitePoint L) → G),
        letI := inst
        Function.Injective e ∧ e none = 0 ∧
        (∀ p, e (some (FinitePoint.flip p)) = -e (some p)) ∧
        ∀ p q, e ((fieldPointEquiv L).symm
          (prod.lift (fieldPoint p) (fieldPoint q) ≫ plus)) = e p + e q) :
    Q473.Variety.Law.FieldCheck (pairOperations plus signOver infinityOrigin) := by
  intro L _ s
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  letI : Algebra ℚ L := φ.hom.toAlgebra
  obtain ⟨G, inst, e, he, hzero, hflip, hadd⟩ := model L
  letI : AddCommGroup G := inst
  let f : (fieldSource L ⟶ fieldTarget) → G := e ∘ (fieldPointEquiv L).symm
  have eval (p : Option (FinitePoint L)) : f (fieldPoint p) = e p :=
    congrArg e ((fieldPointEquiv L).symm_apply_apply p)
  refine ⟨G, inst, f, he.comp (fieldPointEquiv L).symm.injective, ?_, ?_, ?_⟩
  · exact (congrArg f (sign_zero_field plus L)).trans ((eval none).trans hzero)
  · intro x
    obtain ⟨p, rfl⟩ := (fieldPoint_bijective (K := L)).surjective x
    change f (fieldPoint p ≫ signOver) = -f (fieldPoint p)
    rw [sign_field_all, eval, eval]
    cases p with
    | none => change e none = -e none; rw [hzero, neg_zero]
    | some p => exact hflip p
  · intro x y
    obtain ⟨p, rfl⟩ := (fieldPoint_bijective (K := L)).surjective x
    obtain ⟨q, rfl⟩ := (fieldPoint_bijective (K := L)).surjective y
    rw [eval, eval]
    exact hadd p q

end Q473.Legendre473
