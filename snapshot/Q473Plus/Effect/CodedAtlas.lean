import Q473Plus.Effect.ChartSheet
import Q473Plus.Effect.ErasedJacobian
import Q473Plus.Effect.GenericCanonicalTable
import Q473Plus.Effect.GeneratedTableData
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module KaehlerDifferential Atlas LineProjector
variable {K I : Type} [Field K] [Encodable K] [DecidableEq K] {n : ℕ}

def codedSheet (m : ℕ) (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E) :
    ChartSheet K n m :=
  ChartSheet.ofMatrix m (erasedJacobian E ok) (erasedTest E ok)

variable {X : Scheme.{0}} [IsIntegral X] [NumberField K] [Fintype I]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [Smooth π] [IsProper π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 7200000 in
set_option synthInstance.maxSize 1800 in
theorem coded_atlas (e : Fin n ≃ I)
    (E : Fin n → List (Formula K (Fin n)))
    (rel : ∀ i : live g, letI := (baseRing π (projectiveOpen g i)).toAlgebra
                       relations (fun j => allRatio g (e j) i) (E (e.symm i.val)))
    (L : X.Modules) (canonical : fixedCanonical π L) :
    letI := baseField π
    letI : ∀ i : live g, Algebra K Γ(X,projectiveOpen g i) :=
      fun i => (baseRing π (projectiveOpen g i)).toAlgebra
    let m := finrank X.functionField (KaehlerDifferential K X.functionField)
    ∃ ok : ∀ i : live g, ValidJacobianInput (E (e.symm i.val)),
      let S := fun i => codedSheet m (E (e.symm i.val)) (ok i)
      let s := fun i u => chartExpression (fun j => allRatio g (e j) i) ((S i).cut u)
      let T := Σ i, Fin (S i).rows.card
      let U := fun j : T => X.basicOpen (s j.1 j.2)
      (∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i) ∧
      ∃ un : ∀ j, Nonempty (U j),
      ∃ a : Transitions U, fixedCanonical π a.line ∧
        ∀ i j : T, representsFraction (fun k => genericRatios g j.1 (e k))
          ((S j.1).transition (S i.1) j.2 i.2 (e.symm i.1.val))
          (X.presheaf.germ (U i ⊓ U j) (genericPoint X)
            ⟨((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr
                (by simpa using (un i)),
              ((genericPoint_spec X).mem_open_set_iff (U j).isOpen).mpr
                (by simpa using (un j))⟩ (a.val i j)) := by
  classical
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from π]
    infer_instance
  let _ := baseField π
  let V := projectiveOpen g
  have ne : ∀ i, Nonempty (V i) := fun i => i.property
  let _ : ∀ i, Algebra K Γ(X,V i) := fun i => (baseRing π (V i)).toAlgebra
  let x := fun i j => allRatio g (e j) i
  have full (i : live g) : Algebra.adjoin K (Set.range (x i)) = ⊤ := by
    apply top_unique
    rw [← projective_generates π g i]
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm j.val,by simp only [x,e.apply_symm_apply]⟩
  have : ∀ i, IsScalarTower K Γ(X,V i) X.functionField := fun i => affine_base_tower π
  have : ∀ i, IsFractionRing Γ(X,V i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (projective_affine g π i)
  have : ∀ i, Algebra.Smooth K Γ(X,V i) := by
    intro i
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,V i)))) := by
      rw [← rechart_base (projective_affine g π i) (RingEquiv.refl _) π (fun _ => rfl)]
      infer_instance
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  let _ := genericFinite π
  let m := finrank X.functionField (KaehlerDifferential K X.functionField)
  let eqs := fun i : live g => E (e.symm i.val)
  have ok := fun i => validJacobianInput (x i) (full i) (eqs i) (rel i)
  let S := fun i => codedSheet m (eqs i) (ok i)
  let s := fun i u => chartExpression (x i) ((S i).cut u)
  let P := fun i => minorProjector (jacobianSearch (x i) (full i) (eqs i) (rel i)).val (subsetRows n m)
  let row := fun i => ChartSheet.rowEquiv (x i) (full i) (eqs i) (rel i) m
  have ev (i) (u : Fin (S i).rows.card) : s i u = P i (row i u) (row i u) :=
    ChartSheet.cut_eval (x i) (full i) (eqs i) (rel i) m u
  obtain ⟨d,_,hd⟩ := function_field_dimension π
  have dim : Algebra.trdeg K X.functionField = m :=
    hd.trans (congrArg _ (differential_rank_of_trdeg hd))
  have proj (i) : LineProjector (P i) :=
    (canonicalSearchOfTrdeg m dim (x i) (full i) (eqs i) (rel i)).property.1
  have pc := fun i => projector_cover (projective_affine g π i) (P i) (proj i)
  have cov (i) : (⨆ k, X.basicOpen (s i k)) = V i := by
    simp_rw [ev]
    exact ((row i).iSup_comp (g := fun j : surviving (P i) => X.basicOpen (P i j j))).trans (pc i).1
  let T := Σ i, Fin (S i).rows.card
  let U := fun j : T => X.basicOpen (s j.1 j.2)
  have un : ∀ j, Nonempty (U j) := by
    intro j
    unfold U
    rw [ev]
    exact ((pc j.1).2 (row j.1 j.2)).1
  have av : ∀ i, IsAffineOpen (U i) := fun i => (projective_affine g π i.1).basicOpen _
  have cover : iSup U = ⊤ := by
    apply top_unique
    rw [← projective_cover g]
    apply iSup_le
    intro i
    change V i ≤ _
    rw [← cov i]
    exact iSup_le fun j => le_iSup U ⟨i,j⟩
  let A := fun j : T => equationCrossChart X.functionField m (x j.1) (full j.1)
    (eqs j.1) (rel j.1) (row j.1 j.2)
  let _ : ∀ j, Algebra K Γ(X,U j) := fun j => (baseRing π (U j)).toAlgebra
  have reg (j : T) : (A j).regularFrame Γ(X,U j) := by
    apply affine_regular π (projective_affine g π j.1) (av j) n m (x j.1) (full j.1)
      (eqs j.1) (rel j.1) (row j.1 j.2)
    unfold U
    rw [ev]
  let _ : ∀ i j, Algebra K Γ(X,U i ⊓ U j) := fun i j => (baseRing π (U i ⊓ U j)).toAlgebra
  choose l z hz using fun i j => affine_finite_generators π _ ((av i).inf (av j))
  let R : T → Type := fun i => Γ(X,V i.1)
  let _ : ∀ i, Algebra K (R i) := fun i => (baseRing π (V i.1)).toAlgebra
  have : ∀ i, IsScalarTower K (R i) X.functionField := fun i => affine_base_tower π (V := V i.1)
  have : ∀ i, IsFractionRing (R i) X.functionField := fun i =>
    functionField_isFractionRing_of_isAffineOpen X _ (projective_affine g π i.1)
  obtain ⟨a,can,h⟩ := generic_canonical_table π U av cover L canonical A reg R
    (fun i => x i.1) (fun i => full i.1) (fun _ => rfl) l z hz
  refine ⟨ok,cov,un,a,can,?_⟩
  intro i j
  have tr := jacobianTransition_correct (x j.1) (full j.1) (eqs j.1) (rel j.1) g
    (m := m) rfl (row j.1 j.2) (A i) e e j.1 i.1 rfl rfl
  dsimp only at tr
  change representsFraction (fun k => genericRatios g j.1 (e k))
    (jacobianTransition (x j.1) (full j.1) (eqs j.1) (rel j.1)
      ((S j.1).selected j.2) (fun k => e.symm (e ((S i.1).selected i.2 k))) (e.symm i.1.val))
      (((A j).basis rfl).det ((A i).basis rfl)) at tr
  rw [show (fun k => e.symm (e ((S i.1).selected i.2 k))) = (S i.1).selected i.2 from
    funext fun _ => e.symm_apply_apply _] at tr
  have he := h i j
  change (X.presheaf.germ (U i ⊓ U j) (genericPoint X) _ (a.val i j) : X.functionField) =
    ((A j).basis rfl).det ((A i).basis rfl) at he
  exact he.symm ▸ tr

end Q473Plus.Effect.Payload
