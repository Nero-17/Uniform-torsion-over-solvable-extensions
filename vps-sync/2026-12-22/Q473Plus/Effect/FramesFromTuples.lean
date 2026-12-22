import Q473Plus.Effect.TransitionRule
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem frames_from_tuples {I : Type} (d : ℤ × ℤ) (s : I → S × (∀ i, A i))
    (hs : ∀ k, s k ∈ tupleSpace A h t d) (unit : ∀ i, ∃ k, IsUnit ((s k).2 i))
    (cover : iSup (tupleOpen A j) = ⊤)
    (p : X) (hp : ∀ i, p ∈ tupleOpen A j i) (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hp i) (chartLift (j i) a)) = (a : S)) :
    ∃ B : TupleFrames A h t j p hp e d,
      ∃ g : ∀ i, SheafOfModules.over B.M (tupleOpen A j i) ≅ SheafOfModules.unit _,
        ∀ i, B.u i = frameOfIso B.M _ (g i) := by
  let r := fun i k => chartLift (j i) ((s k).2 i)
  have coord (i k) : e (X.presheaf.germ _ p (hp i) (r i k)) = (s k).1 * chartFactor h t d i :=
    (realize i _).trans (section_value_generic A h t _ _ (hs k) i)
  have units (i) : ∃ k, IsUnit (r i k) := by
    obtain ⟨k,hk⟩ := unit i
    exact ⟨k,chartLift_unit _ _ hk⟩
  choose q hq using ratio_sections _ p hp e _ r _ coord units
  have nz (i) : chartFactor h t d i ≠ 0 := by
    unfold chartFactor
    exact mul_ne_zero (h i ^ d.1).ne_zero (t i ^ d.2).ne_zero
  obtain ⟨a,ha⟩ := make_transitions _ p hp e _ nz q hq
  refine ⟨⟨a.line,fun i => frameOfIso a.line _ (a.triv i),a.val,?_,a.frame_rule,
    fun i => iso_local_frame _ _ (a.triv i),?_,?_⟩,a.triv,fun _ => rfl⟩
  · rw [ha]
    exact hq
  · intro F _ x
    obtain ⟨i,g⟩ := point_chart _ cover x
    exact frame_rank _ _ (a.triv i) x g
  · intro F _ x i g
    exact frame_nonzero _ _ (a.triv i) x g
end
end Q473Plus.Effect.Payload
