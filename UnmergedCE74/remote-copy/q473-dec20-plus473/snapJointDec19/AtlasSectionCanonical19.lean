import AtlasSectionClosureData
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4200
theorem canonical_refined_cover19 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
    (D : X.Modules) (can : fixedCanonical π D)
    (triv : fixedCanonical π D → ∀ (x : X) (W : X.Opens), x ∈ W →
      ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧ Nonempty (SheafOfModules.over D U ≅ SheafOfModules.unit _))
    (V : X.Opens) (hv : genericPoint X ∈ V) :
    ∃ (r : ℕ) (U : Fin r → X.Opens) (idx : Fin r → live g) (i : Fin r),
      (∀ j, Nonempty (U j)) ∧ (∀ j, U j ≤ projectiveOpen g (idx j)) ∧
      U i ≤ V ∧ (∀ j, Nonempty (SheafOfModules.over D (U j) ≅ SheafOfModules.unit _)) ∧
      iSup U = ⊤ ∧ ∀ j, genericPoint X ∈ U j := by
  classical
  have h : ∀ x : X, ∃ j : live g, x ∈ projectiveOpen g j := by
    intro x
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [projective_cover g]
    trivial
  choose j hj using h
  let W := fun x : X => projectiveOpen g (j x) ⊓ (if x = genericPoint X then V else ⊤)
  have hw : ∀ x : X, x ∈ W x := by
    intro x
    refine ⟨hj x, ?_⟩
    split
    · subst x; exact hv
    · trivial
  choose U hu sub f using fun x => triv can x (W x) (hw x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (by intro x _; exact Set.mem_iUnion.mpr ⟨x,hu x⟩)
  let t := insert (genericPoint X) s
  let e := (Fintype.equivFin (↥t)).symm
  let a : ↥t := ⟨genericPoint X, Finset.mem_insert_self _ _⟩
  refine ⟨_, fun k => U (e k).val, fun k => j (e k).val, e.symm a,
    fun k => ⟨⟨_,hu (e k).val⟩⟩, fun k => (sub _).trans inf_le_left, ?_,
    fun k => f _, ?_, ?_⟩
  · change U (e (e.symm a)).val ≤ V
    rw [e.apply_symm_apply]
    exact (sub (genericPoint X)).trans (inf_le_right.trans (by simp))
  · apply top_unique
    intro x _
    have hx : x ∈ ⋃ y ∈ s, (U y : Set X) := hs (Set.mem_univ x)
    obtain ⟨y,hy,hm⟩ := Set.mem_iUnion₂.mp hx
    let b : ↥t := ⟨y, Finset.mem_insert_of_mem hy⟩
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨e.symm b, ?_⟩
    rw [e.apply_symm_apply]
    exact hm
  · intro k
    exact ((genericPoint_spec X).mem_open_set_iff (U (e k).val).isOpen).mpr
      (by simpa using (show Nonempty (U (e k).val) from ⟨⟨_,hu _⟩⟩))
#print axioms canonical_refined_cover19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags



