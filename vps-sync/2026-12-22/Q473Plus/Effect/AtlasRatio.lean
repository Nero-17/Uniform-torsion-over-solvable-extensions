import Q473Plus.Effect.PadCoordinates
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (aff : ∀ i, IsAffineOpen (U i))

theorem atlas_scalar (i : J) {V : X.Opens} (sub : U i ≤ V)
    (hv : ⊤ ≤ (atlasMap π U aff i) ⁻¹ᵁ V) (s : Γ(X,V)) :
    (chartScalar (R := imageRing π (U i)) (atlasMap π U aff i) hv s : X.functionField) =
      X.presheaf.germ V (genericPoint X) (sub (((genericPoint_spec X).mem_open_set_iff
        (U i).isOpen).mpr (by simpa using (show Nonempty (U i) from inferInstance)))) s := by
  letI := baseField π
  letI := (baseRing π (U i)).toAlgebra
  let j := atlasMap π U aff i
  have hu : ⊤ ≤ j ⁻¹ᵁ U i := by
    exact (j.preimage_image_eq ⊤).ge.trans (congrArg (fun W : X.Opens => j ⁻¹ᵁ W) (atlas_range π U aff i)).le
  let a := homOfLE sub
  rw [← scalar_res j a hu hv s]
  have h : chartScalar j hu (X.presheaf.map a.op s) = imageEquiv π (U i) (X.presheaf.map a.op s) :=
    ConcreteCategory.congr_hom (rechart_app (aff i) (imageEquiv π (U i)).toRingEquiv hu) _
  rw [h]
  exact ConcreteCategory.congr_hom (X.presheaf.germ_res a (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr
      (by simpa using (show Nonempty (U i) from inferInstance)))) s

theorem atlas_ratio (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (i : J) (q : live g) (hv : ⊤ ≤ (atlasMap π U aff i) ⁻¹ᵁ projectiveOpen g (idx i)) :
    letI := baseField π
    let A := fun j => imageRing π (U j)
    ∀ H ∈ tupleSpace A (fun j => pivots g (idx j)) t (1,0),
      H.1 = (pivots g q : X.functionField)⁻¹ →
      H.2 i = chartScalar (atlasMap π U aff i) hv (allRatio g q.val (idx i)) := by
  dsimp only
  rintro _ ⟨s,rfl⟩ hs
  apply Subtype.ext
  rw [atlas_scalar π U aff i (sub i)]
  change s.val = _ at hs
  change s.val * chartFactor (fun j => pivots g (idx j)) t (1,0) i = ratioGeneric g q (idx i)
  rw [hs,projective_ratios]
  simp [chartFactor,div_eq_mul_inv,mul_comm]
end
end Q473Plus.Effect.Payload
