import Q473Plus.Effect.PrincipalFinCharts
import Q473Plus.Effect.TableException
import Q473Plus.Effect.SchemeCitations
import Q473Plus.Effect.ProjectiveGenerates
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module KaehlerDifferential Atlas
variable {X : Scheme.{0}} [IsIntegral X] {K I : Type} [Field K] [NumberField K]
  [Fintype I] {n : ℕ} (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [Smooth π] [IsProper π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxSize 1800 in
theorem generated_table_data [Encodable K] (e : Fin n ≃ I)
    (E : Fin n → List (Formula K (Fin n)))
    (rel : ∀ i : live g, letI := (baseRing π (projectiveOpen g i)).toAlgebra
                       relations (fun j => allRatio g (e j) i) (E (e.symm i.val)))
    (L : X.Modules) (canonical : fixedCanonical π L) :
    ∃ (r : live g → ℕ) (s : ∀ i, Fin (r i) → Γ(X,projectiveOpen g i))
      (a : Transitions (fun j : Σ i, Fin (r i) => X.basicOpen (s j.1 j.2))),
      (∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i) ∧
      (∀ j : Σ i, Fin (r i), Nonempty (X.basicOpen (s j.1 j.2))) ∧ fixedCanonical π a.line := by
  classical
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from π]
    infer_instance
  let _ := baseField π
  let V := projectiveOpen g
  have ne : ∀ i, Nonempty (V i) := fun i => i.property
  let _ : ∀ i, Algebra K Γ(X,V i) := fun i => (baseRing π (V i)).toAlgebra
  have full (i : live g) :
      Algebra.adjoin K (Set.range fun j => allRatio g (e j) i) = ⊤ := by
    apply top_unique
    rw [← projective_generates π g i]
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm j.val,by simp only [e.apply_symm_apply]⟩
  choose r s hne A cov reg x gen hx using fun i : live g =>
    principal_fin_charts π (projective_affine g π i) n _ (full i) _ (rel i)
  let T := Σ i, Fin (r i)
  let U : T → X.Opens := fun i => X.basicOpen (s i.1 i.2)
  have un : ∀ i, Nonempty (U i) := fun i => hne i.1 i.2
  have av : ∀ i, IsAffineOpen (U i) := fun i => (projective_affine g π i.1).basicOpen _
  have cover : iSup U = ⊤ := by
    apply top_unique
    rw [← projective_cover g]
    apply iSup_le
    intro i
    rw [← cov i]
    exact iSup_le fun j => le_iSup U ⟨i,j⟩
  let _ : ∀ i j, Algebra K Γ(X,U i ⊓ U j) := fun i j => (baseRing π (U i ⊓ U j)).toAlgebra
  choose l z hz using fun i j => affine_finite_generators π _ ((av i).inf (av j))
  let R : T → Type := fun i => Γ(X,V i.1)
  let _ : ∀ i, Algebra K (R i) := fun i => (baseRing π (V i.1)).toAlgebra
  have : ∀ i, IsScalarTower K (R i) X.functionField := fun i => affine_base_tower π (V := V i.1)
  have : ∀ i, IsFractionRing (R i) X.functionField := fun i =>
    functionField_isFractionRing_of_isAffineOpen X _ (projective_affine g π i.1)
  obtain ⟨a,can,_⟩ := generate_canonical_table π U av cover L canonical
    (fun i => A i.1 i.2) (fun i => reg i.1 i.2) R
    (fun i => x i.1 i.2) (fun i => gen i.1 i.2) (fun i => hx i.1 i.2) l z hz
  exact ⟨r,s,a,cov,un,can⟩
end Q473Plus.Effect.Payload
