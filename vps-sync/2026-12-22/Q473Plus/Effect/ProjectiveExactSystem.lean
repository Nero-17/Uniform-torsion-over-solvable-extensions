import Q473Plus.Effect.StandardChartEquation
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 600000 in
theorem projective_exact_system {l : ℕ} (e : Fin l ≃ live g)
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
  let J := Σ i, Fin (n i)
  let U := fun j : J => X.basicOpen (s j.1 j.2)
  letI : ∀ j, Nonempty (U j) := hs
  letI : ∀ i, Nonempty (projectiveOpen g i) := fun i => i.property
  letI : ∀ i, Algebra K Γ(X,projectiveOpen g i) := fun i => (baseRing π _).toAlgebra
  choose H hm hv using projective_tuple π g (J := J) Sigma.fst U
    (fun j => X.basicOpen_le _) t
  refine ⟨fun q => H (e q), fun q => imageRing π (projectiveOpen g (e q)),
    fun q j => imageEquiv π _ (s (e q) j), fun q => hm _, ?_, ?_, ?_,
    fun q _ => hv _, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨e.symm j.1, by dsimp only; rw [e.apply_symm_apply]; exact hv _⟩
  · intro q
    rw [hv]
    exact inv_ne_zero (pivots g _).ne_zero
  · intro q
    dsimp only
    rw [projective_image π g (e q)]
    congr 1
    ext x
    simp only [Set.mem_range,hv,inv_div_inv]
    exact ⟨fun ⟨i,hi⟩ => ⟨e.symm i,by simpa using hi⟩,fun ⟨j,hj⟩ => ⟨e j,hj⟩⟩
  · intro q j
    letI := hs ⟨e q,j⟩
    exact image_nonzero π _ _
  · intro q
    exact image_cover π _ (projective_affine g π _) _ (cover (e q))
  · have onto : Function.Surjective (fun z : Σ q, Fin (n (e q)) => (⟨e z.1,z.2⟩ : J)) := by
      rintro ⟨i,k⟩
      obtain ⟨q,rfl⟩ := e.surjective i
      exact ⟨⟨q,k⟩,rfl⟩
    exact ⟨Function.surjInv onto,Function.rightInverse_surjInv onto⟩
  · intro q j
    letI := hs ⟨e q,j⟩
    exact image_basic_eq π _ (projective_affine g π _) _
end
end Q473Plus.Effect.Payload
