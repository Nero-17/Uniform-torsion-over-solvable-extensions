import Q473Plus.Effect.ProjectiveExactSystem
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 600000 in
theorem live_exact_system {l : ℕ} (e : Fin l ≃ live g)
    (n : live g → ℕ) (s : ∀ i, Fin (n i) → Γ(X,projectiveOpen g i))
    (cover : ∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i)
    (hs : ∀ j : Σ i, Fin (n i), Nonempty (X.basicOpen (s j.1 j.2)))
    (t : (Σ i, Fin (n i)) → X.functionFieldˣ) :
    letI := baseField π
    let J := Σ i, Fin (n i)
    let U := fun j : J => X.basicOpen (s j.1 j.2)
    letI : ∀ j, Nonempty (U j) := hs
    let A := fun j => imageRing π (U j)
    let h := fun j : J => pivots g j.1
    let idx := fun q (j : Fin (n (e q))) => (⟨e q,j⟩ : J)
    ∃ (H : Fin l → X.functionField × (∀ j, A j))
      (B : Fin l → Subalgebra K X.functionField) (cuts : ∀ q, Fin (n (e q)) → B q),
      (∀ q, H q ∈ tupleSpace A h t (1,0)) ∧
      (∀ q, (H q).1 = (pivots g (e q) : X.functionField)⁻¹) ∧
      (∀ j, ∃ q, (H q).1 = (h j : X.functionField)⁻¹) ∧
      (∀ q, (H q).1 ≠ 0) ∧
      (∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1)) ∧
      (∀ q j, (H q).1 = (h (idx q j) : X.functionField)⁻¹) ∧
      (∀ q j, (cuts q j : X.functionField) ≠ 0) ∧
      (∀ q, Ideal.span (Set.range (cuts q)) = ⊤) ∧
      (∃ back : J → Σ q, Fin (n (e q)), ∀ j, idx (back j).1 (back j).2 = j) ∧
      ∀ q j, A (idx q j) = Algebra.adjoin K
        (insert (cuts q j : X.functionField)⁻¹ (B q : Set X.functionField)) := by
  letI := baseField π
  obtain ⟨H,B,cuts,mem,pivot,nz,coord,piv,cnz,cov,back,eq⟩ :=
    projective_exact_system π g e n s cover hs t
  refine ⟨H,B,cuts,mem,?_,pivot,nz,coord,piv,cnz,cov,back,eq⟩
  intro q
  by_cases h : Nonempty (Fin (n (e q)))
  · exact piv q h.some
  · haveI : IsEmpty (Fin (n (e q))) := not_nonempty_iff.mp h
    have bad := cov q
    rw [Set.range_eq_empty,Ideal.span_empty] at bad
    exact (bot_ne_top bad).elim
end
end Q473Plus.Effect.Payload
