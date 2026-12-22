import Q473Plus.Effect.AtlasRatio
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {L J I : Type} [Field L] {X : Scheme.{0}} [IsIntegral X]
set_option maxHeartbeats 1600000 in
theorem projective_tuple_regular (π : X ⟶ Spec (CommRingCat.of L))
    (U : J → X.Opens) [∀ j, Nonempty (U j)]
    (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ j, U j ≤ projectiveOpen g (idx j))
    (t : J → X.functionFieldˣ) {l : ℕ} (d : Fin l ≃ live g) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let h := fun k => pivots g (idx k)
    ∀ q j, (pivots g (d q) : X.functionField)⁻¹ * chartFactor h t (1,0) j ∈ A j := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let h := fun k => pivots g (idx k)
  intro _ _ q j
  let a := homOfLE (sub j)
  let s := allRatio g (d q).val (idx j)
  have hp : genericPoint X ∈ U j :=
    ((genericPoint_spec X).mem_open_set_iff (U j).isOpen).mpr
      (by simpa using (show Nonempty (U j) from inferInstance))
  letI := (baseRing π (U j)).toAlgebra
  let r := imageEquiv π (U j) (X.presheaf.map a.op s)
  have hr : (r : X.functionField) = ratioGeneric g (d q) (idx j) :=
    ConcreteCategory.congr_hom (X.presheaf.germ_res a (genericPoint X) hp) s
  rw [projective_ratios] at hr
  have hm := r.property
  change (r : X.functionField) ∈ A j at hm
  rw [hr] at hm
  simpa [h, chartFactor, div_eq_mul_inv, mul_comm] using hm
#print axioms projective_tuple_regular
end Q473Plus.Effect.Payload
