import Q473Plus.Effect.SectionRefinement
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) {J : Type}

def hasDifferentialTransitions (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (av : ∀ i, IsAffineOpen (U i)) : Prop :=
  letI := baseField π
  letI : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
  letI : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun _ => affine_base_tower π
  letI : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
  letI : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
  let n := finrank X.functionField (KaehlerDifferential K X.functionField)
  ∃ (b : ∀ i, Basis (Fin n) Γ(X,U i) (KaehlerDifferential K Γ(X,U i)))
    (x : ∀ i, Fin n → Γ(X,U i)), (∀ i k, b i k = D K Γ(X,U i) (x i k)) ∧
    ∃ a : Transitions U, ∀ i j, X.germToFunctionField (U i ⊓ U j) (a.val i j) =
      (overlapBasis X.functionField (nonZeroDivisors Γ(X,U j)) (b j)).det
        (overlapBasis X.functionField (nonZeroDivisors Γ(X,U i)) (b i))

theorem standard_transitions (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (av : ∀ i, IsAffineOpen (U i)) (aw : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (std : ∀ i, letI := (baseRing π (U i)).toAlgebra
                Algebra.IsStandardSmooth K Γ(X,U i)) : hasDifferentialTransitions π U av := by
  let _ := baseField π
  let _ : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
  have : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun _ => affine_base_tower π
  have : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
  let n := finrank X.functionField (KaehlerDifferential K X.functionField)
  have aux (i : J) : ∃ (b : Basis (Fin n) Γ(X,U i) (KaehlerDifferential K Γ(X,U i)))
      (x : Fin n → Γ(X,U i)), ∀ k, b k = D K Γ(X,U i) (x k) := by
    have := std i
    obtain ⟨ι,σ,_,_,P,e,_⟩ := standard_generic_basis (R := Γ(X,U i)) (K := K) X.functionField
    exact ⟨chartDifferentials P e,fun k => P.val (e.symm k),chartDifferentials_apply P e⟩
  choose b x h using aux
  exact ⟨b,x,h,affine_differential_transitions π U av aw n b x h⟩

theorem smooth_transitions [Smooth π] [X.IsSeparated] [Finite J]
    (U : J → X.Opens) (av : ∀ i, IsAffineOpen (U i)) (cover : (⨆ i, U i) = ⊤) :
    ∃ (I : Type) (_ : Finite I) (W : I → X.Opens) (_ : ∀ i, Nonempty (W i))
      (aff : ∀ i, IsAffineOpen (W i)), (⨆ i, W i) = ⊤ ∧
        (∀ i, ∃ j, W i ≤ U j) ∧ hasDifferentialTransitions π W aff := by
  choose t ht std using fun i => section_refinement π (av i)
  let I := Σ i, ↥(t i)
  let W : I → X.Opens := fun i => X.basicOpen i.2.val
  have ne : ∀ i, Nonempty (W i) := fun i => (std i.1 i.2).1
  have aff : ∀ i, IsAffineOpen (W i) := fun i => (std i.1 i.2).2.1
  refine ⟨I,inferInstance,W,ne,aff,?_,fun i => ⟨i.1,X.basicOpen_le _⟩,
    standard_transitions π W aff (fun i j => (aff i).inf (aff j))
      (fun i => (std i.1 i.2).2.2)⟩
  apply top_unique
  rw [← cover]
  apply iSup_le
  intro i
  rw [← ht i]
  exact iSup_le fun s => le_iSup W ⟨i,s⟩
end
end Q473Plus.Effect.Payload
