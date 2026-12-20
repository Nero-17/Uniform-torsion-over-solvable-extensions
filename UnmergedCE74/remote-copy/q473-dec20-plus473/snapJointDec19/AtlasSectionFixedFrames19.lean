import AtlasSectionPrincipalParameters19
import AtlasSectionFourCharts19
import AtlasSectionReverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem fixed_fin_frames19 {I : Type} [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (g : X ⟶ projective I)
    (n : live g → ℕ)
    (s : ∀ j, Fin (n j) → Γ(X,projectiveOpen g j))
    (charts : ∀ j, (⨆ a, X.basicOpen (s j a)) = projectiveOpen g j)
    (ne : ∀ j : Σ j, Fin (n j), Nonempty (X.basicOpen (s j.1 j.2)))
    (k : live g) :
    let J := Σ j, Fin (n j)
    letI : Fintype J := Fintype.ofFinite J
    let e := Fintype.equivFin J
    let U := fun q => X.basicOpen (s (e.symm q).1 (e.symm q).2)
    let idx := fun q => (e.symm q).1
    ∃ i, U i ≤ projectiveOpen g k ∧ idx i = k ∧
      iSup U = ⊤ ∧ (∀ q, genericPoint X ∈ U q) ∧
      ∀ q, U q ≤ projectiveOpen g (idx q) := by
  classical
  intro J
  letI : Fintype J := Fintype.ofFinite J
  intro e U idx
  let W := fun j : J => X.basicOpen (s j.1 j.2)
  have sub (j : J) : W j ≤ projectiveOpen g j.1 := X.basicOpen_le _
  have hk := live_point g k
  rw [← charts k] at hk
  obtain ⟨a,_⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
  refine ⟨e ⟨k,a⟩, ?_, ?_, ?_, ?_,fun q => sub (e.symm q)⟩
  · change W (e.symm (e ⟨k,a⟩)) ≤ projectiveOpen g k
    rw [Equiv.symm_apply_apply]
    exact sub ⟨k,a⟩
  · change (e.symm (e ⟨k,a⟩)).1 = k
    rw [Equiv.symm_apply_apply]
  · apply top_unique
    rw [← projective_cover g]
    apply iSup_le
    intro j
    rw [← charts j]
    apply iSup_le
    intro p
    simpa only [Equiv.symm_apply_apply] using
      (le_iSup (fun q => W (e.symm q)) (e ⟨j,p⟩))
  · intro q
    exact ((genericPoint_spec X).mem_open_set_iff (U q).isOpen).mpr
      (by simpa using (show Nonempty (U q) from ne (e.symm q)))
#print axioms fixed_fin_frames19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

