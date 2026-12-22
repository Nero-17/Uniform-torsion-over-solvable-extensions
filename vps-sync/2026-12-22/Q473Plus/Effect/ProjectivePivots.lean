import Q473Plus.Effect.ProjectivePull
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I : Type} {X : Scheme.{0}} [IsIntegral X] (g : X ⟶ projective I)

theorem live_point (i : live g) : genericPoint X ∈ projectiveOpen g i :=
  ((genericPoint_spec X).mem_open_set_iff (projectiveOpen g i).isOpen).mpr
    (by simpa using i.property)

theorem has_live : Nonempty (live g) := by
  have h : genericPoint X ∈ iSup (projectiveOpen g) := by rw [projective_cover]; trivial
  obtain ⟨i,_⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨i⟩

def ratioGeneric (i j : live g) : X.functionField :=
  X.presheaf.germ _ (genericPoint X) (live_point g j) (projectiveRatio g i j)

theorem ratioGeneric_unit (i j : live g) : IsUnit (ratioGeneric g i j) := by
  apply (X.mem_basicOpen (projectiveRatio g i j) _ (live_point g j)).mp
  rw [← projective_cut]
  exact ⟨live_point g j,live_point g i⟩

def pivots (i : live g) : X.functionFieldˣ :=
  (ratioGeneric_unit g (has_live g).some i).unit

theorem projective_ratios (i j : live g) :
    ratioGeneric g i j = (pivots g j : X.functionField) / (pivots g i : X.functionField) := by
  apply (eq_div_iff (pivots g i).ne_zero).mpr
  rw [mul_comm]
  exact projective_mul g (genericPoint X) (has_live g).some i j (live_point g i) (live_point g j)
end
end Q473Plus.Effect.Payload
