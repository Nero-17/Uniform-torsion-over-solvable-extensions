import Q473Plus.Effect.LiveExactSystem
import Q473Plus.Effect.ProjectiveDenSearch
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 600000 in
theorem live_exact_system_with_cuts {l : ℕ} (e : Fin l ≃ live g)
    (n : live g → ℕ) (s : ∀ i, Fin (n i) → Γ(X,projectiveOpen g i))
    (cover : ∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i)
    (hs : ∀ j : Σ i, Fin (n i), Nonempty (X.basicOpen (s j.1 j.2)))
    (t : (Σ i, Fin (n i)) → X.functionFieldˣ) :
    letI := baseField π
    letI : ∀ i, Nonempty (projectiveOpen g i) := fun i => i.property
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
      (∀ q j, (cuts q j : X.functionField) = X.germToFunctionField _ (s (e q) j)) ∧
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
    fun q j => imageEquiv π _ (s (e q) j), fun q => hm _, fun q => hv _, fun _ _ => rfl, ?_, ?_, ?_,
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
open Atlas
variable {I K : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)

def liveHCode {n l : ℕ} (D : Fin l → Fin n) (anchor : Fin n) (q : Fin l) :
    FractionPair K n := (.var (D q),.var anchor)

def liveCutCode {n : ℕ} (i : Fin n) (cut : Formula K (Fin n)) : FractionPair K n :=
  FractionPair.subst (fun r => (.var r,.var i)) cut

theorem liveHCode_rep [Algebra K X.functionField] {n l : ℕ}
    (e : Fin n ≃ I) (d : Fin l ≃ live g) (base : live g)
    (anchor : Fin n) (ha : anchor = e.symm (has_live g).some.val)
    {W : Type} (H : Fin l → X.functionField × W)
    (he : ∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹) (q : Fin l) :
    representsFraction (K := K) (fun k => genericRatios g base (e k))
      (liveHCode (fun k => e.symm (d k).val) anchor q)
      (H q).1 := by
  rw [he,ha]
  have one : (pivots g (has_live g).some : X.functionField) = 1 := by
    change ratioGeneric g (has_live g).some (has_live g).some = 1
    rw [projective_ratios,div_self (pivots g _).ne_zero]
  have h := pivotCode_correct (K := K) g e base id (d q) (has_live g).some
  simp only [id_eq,one,one_div] at h
  exact h

theorem liveCutCode_rep {n : ℕ} (e : Fin n ≃ I) (base i : live g)
    [Nonempty (projectiveOpen g i)] (s : Γ(X,projectiveOpen g i))
    (cut : Formula K (Fin n))
    (hcut : letI := (baseRing π (projectiveOpen g i)).toAlgebra
            s = chartExpression (fun k => allRatio g (e k) i) cut)
    (u : X.functionField) (hu : u = X.germToFunctionField _ s) :
    letI := baseField π
    representsFraction (fun k => genericRatios g base (e k))
      (liveCutCode (e.symm i.val) cut) u := by
  letI := baseField π
  letI := (baseRing π (projectiveOpen g i)).toAlgebra
  have hs : X.germToFunctionField _ s =
      chartExpression (fun r => genericRatios g i (e r)) cut := by
    rw [hcut]
    exact expression_map (chartEmbedding π (projectiveOpen g i))
      (fun r => allRatio g (e r) i) cut
  rw [hu,hs]
  apply FractionPair.subst_rep
  intro r
  simpa only [Equiv.symm_apply_apply] using projective_fraction (K := K) g e base i (e r)

end Q473Plus.Effect.Payload

