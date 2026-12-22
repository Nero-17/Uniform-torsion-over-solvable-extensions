import Q473Plus.Effect.TraceDimension
import Q473Plus.Effect.EquationAtlasCheck
import Q473Plus.Effect.CodedAtlas
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module KaehlerDifferential Atlas LineProjector
variable {K I : Type} [Field K] [Encodable K] [DecidableEq K] {n : ℕ}

variable {X : Scheme.{0}} [IsIntegral X] [NumberField K] [Fintype I]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [Smooth π] [IsProper π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 7200000 in
set_option synthInstance.maxSize 1800 in
theorem projective_trace (e : Fin n ≃ I)
    (E : Fin n → List (Formula K (Fin n)))
    (rel : ∀ i : live g, letI := (baseRing π (projectiveOpen g i)).toAlgebra
                       relations (fun j => allRatio g (e j) i) (E (e.symm i.val)))
    (j : live g) (ok : ValidJacobianInput (E (e.symm j.val))) (dim : ℕ) :
    traceDimension (E (e.symm j.val)) ok dim = true ↔ topologicalKrullDim X = dim := by
  classical
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from π]
    infer_instance
  let _ := baseField π
  let V := projectiveOpen g
  have ne : ∀ i, Nonempty (V i) := fun i => i.property
  let _ : ∀ i, Algebra K Γ(X,V i) := fun i => (baseRing π (V i)).toAlgebra
  let x := fun i j => allRatio g (e j) i
  have full (i : live g) : Algebra.adjoin K (Set.range (x i)) = ⊤ := by
    apply top_unique
    rw [← projective_generates π g i]
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm j.val,by simp only [x,e.apply_symm_apply]⟩
  have : ∀ i, IsScalarTower K Γ(X,V i) X.functionField := fun i => affine_base_tower π
  have : ∀ i, IsFractionRing Γ(X,V i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (projective_affine g π i)
  have : ∀ i, Algebra.Smooth K Γ(X,V i) := by
    intro i
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,V i)))) := by
      rw [← rechart_base (projective_affine g π i) (RingEquiv.refl _) π (fun _ => rfl)]
      infer_instance
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  rw [traceDimension_correct X.functionField (x j) (full j) _ (rel j)]
  obtain ⟨m,hd,ht⟩ := function_field_dimension π
  rw [hd,ht]
  constructor <;> intro h <;> exact_mod_cast h

variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (solve : Query K Empty → Bool) (ref : Atlas.Query.SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (P : Fin n → List (Formula K (Fin n))) (code : ℕ)
    (accept : equationAtlasCheck solve P code = true)

include ref correct accept in
theorem firstValid : ValidJacobianInput (P ((liveIndices P).min'
    ((equation_atlas_check_iff solve ref correct P).mp ⟨code,accept⟩).1.1)) :=
  (((equation_atlas_check_iff solve ref correct P).mp ⟨code,accept⟩).1.2 _
    (Finset.min'_mem _ _)).1

def dimensionAtlasCheck (dim : ℕ) : Bool :=
  decide (0 < dim) && traceDimension _ (firstValid solve ref correct P code accept) dim

theorem dimensionAtlasCheck_iff (dim : ℕ) :
    dimensionAtlasCheck solve ref correct P code accept dim = true ↔
      0 < dim ∧ topologicalKrullDim (equationTarget P) = dim := by
  obtain ⟨integ,sm,pr,cl,all⟩ := equation_atlas_checked solve ref correct P code accept
  let i := (liveIndices P).min' ((equation_atlas_check_iff solve ref correct P).mp ⟨code,accept⟩).1.1
  let j : live (equationCoordinates P) := ⟨i,(liveIndices_spec (equationBase P)
    (equationCoordinates P) (Equiv.refl _) P all i).mp (Finset.min'_mem _ _)⟩
  unfold dimensionAtlasCheck
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun _ => projective_trace (equationBase P) (equationCoordinates P)
    (Equiv.refl _) P (allPatchRelations.liveOnly _ _ _ _ all) j _ dim
end Q473Plus.Effect.Payload
