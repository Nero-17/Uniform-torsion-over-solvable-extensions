import Q473Plus.Effect.FiniteRefinement
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

include π in
theorem projective_data [Finite I] (D : X.Modules) (line : isLineModule D) :
    ∃ (n : live g → ℕ) (s₀ : ∀ i, Fin (n i) → Γ(X,projectiveOpen g i)),
      let J := Σ i, Fin (n i)
      let idx : J → live g := Sigma.fst
      let s : ∀ j : J, Γ(X,projectiveOpen g (idx j)) := fun j => s₀ j.1 j.2
      (∀ i, (⨆ k, X.basicOpen (s₀ i k)) = projectiveOpen g i) ∧
      (⨆ j : J, X.basicOpen (s j)) = ⊤ ∧ Nonempty J ∧
      ∃ (hs : ∀ i, Nonempty (X.basicOpen (s i)))
        (triv : ∀ i, SheafOfModules.over D (X.basicOpen (s i)) ≅ SheafOfModules.unit _),
    letI := baseField π
    let U := fun i => X.basicOpen (s i)
    letI : ∀ i, Nonempty (U i) := hs
    let A := fun i => imageRing π (U i)
    let h := fun i => pivots g (idx i)
    let p := genericPoint X
    ∃ (hp : ∀ i, p ∈ U i) (t f : J → X.functionFieldˣ) (δ : J → ℕ)
      (ratios : ∀ i q, (f i : X.functionField) * (h q : X.functionField) ^ δ i ∈ A q),
      (∀ i, IsUnit (⟨_,ratios i i⟩ : A i)) ∧
      (∀ i q, (t i : X.functionField) / (t q : X.functionField) ∈
        Algebra.adjoin K (insert (((f i : X.functionField) * (h q : X.functionField) ^ δ i)⁻¹)
          (A q : Set X.functionField))) ∧
      ∀ i k, chartFactor h t (0,1) i • D.presheaf.germ _ p (hp i)
        (frameOfIso D (U i) (triv i)) =
      chartFactor h t (0,1) k • D.presheaf.germ _ p (hp k)
        (frameOfIso D (U k) (triv k)) := by
  classical
  obtain ⟨n,s,hs,cover,all,ne,⟨u⟩⟩ := finite_refinement π g D line
  letI := Fintype.ofFinite (live g)
  letI : Nonempty (Σ i, Fin (n i)) := ne
  refine ⟨n,s,cover,all,ne,fun j => hs j.1 j.2,u,?_⟩
  exact projective_overlap π g (J := Σ i, Fin (n i)) Sigma.fst (fun j => s j.1 j.2)
    (fun j => hs j.1 j.2) D u
end
end Q473Plus.Effect.Payload
