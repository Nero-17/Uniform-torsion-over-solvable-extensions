import Q473Plus.Effect.RegularBasis
import Q473Plus.Effect.CanonicalTransitionAtlas
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Atlas
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K] [CharZero K]
  (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] [X.IsSeparated]
  (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (av : ∀ i, IsAffineOpen (U i))

omit [X.IsSeparated] in
theorem genericFinite :
    letI := baseField π
    FiniteDimensional X.functionField (KaehlerDifferential K X.functionField) := by
  let _ := baseField π
  obtain ⟨n,_,ht⟩ := function_field_dimension π
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K X.functionField
  have card : Cardinal.mk (Fin n) = Cardinal.mk B := by
    rw [hB.cardinalMk_eq_trdeg, ht]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp card
  obtain ⟨b,_⟩ := Atlas.differential_basis (hB.comp_equiv e)
  exact Module.Finite.of_basis b

include av in
theorem table_canonical (cover : iSup U = ⊤)
    (L : X.Modules) (canonical : fixedCanonical π L) :
    letI := baseField π
    letI : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
    letI : ∀ i j, Algebra K Γ(X,U i ⊓ U j) := fun i j => (baseRing π (U i ⊓ U j)).toAlgebra
    letI : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
    letI := genericFinite π
    ∀ (A : J → CrossChart K X.functionField
        (finrank X.functionField (KaehlerDifferential K X.functionField))),
      (∀ i, (A i).regularFrame Γ(X,U i)) →
      ∀ (n : J → J → ℕ) (z : ∀ i j, Fin (n i j) → Γ(X,U i ⊓ U j))
        (table : ∀ i j, {q : Formula K (Fin (n i j)) //
          X.germToFunctionField (U i ⊓ U j) (chartExpression (z i j) q) =
            ((A j).basis rfl).det ((A i).basis rfl)}),
      ∃ a : Transitions U, fixedCanonical π a.line ∧
        ∀ i j, a.val i j = chartExpression (z i j) (table i j).val := by
  let _ := baseField π
  let _ : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
  let _ : ∀ i j, Algebra K Γ(X,U i ⊓ U j) := fun i j => (baseRing π (U i ⊓ U j)).toAlgebra
  have : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
  have : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun _ => affine_base_tower π
  have : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
  have : ∀ i, Algebra.Smooth K Γ(X,U i) := by
    intro i
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,U i)))) := by
      rw [← rechart_base (av i) (RingEquiv.refl _) π (fun _ => rfl)]
      infer_instance
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  let _ := genericFinite π
  intro A reg n z table
  have hp (i : J) : genericPoint X ∈ U i :=
    ((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr
      (by simpa using (show Nonempty (U i) from inferInstance))
  obtain ⟨a,eq,det⟩ := table_transitions U (genericPoint X) hp (RingEquiv.refl X.functionField)
    rfl A n z table
  refine ⟨a,?_,eq⟩
  choose b x hb he using fun i => (A i).regular_basis rfl (reg i)
  have hc := canonical
  obtain ⟨line,d,M,dim,⟨δ,hδ⟩,_,w,hw⟩ := hc
  have e := rank_matches π d dim
  subst d
  choose f frame using fun i => coordinate_generators π δ hδ w hw line (U i) (av i)
    (b i) (x i) (hb i)
  apply coordinate_canonical π U av (fun i j => (av i).inf (av j)) a cover M L canonical
    δ w f x frame b hb
  intro i j
  rw [he,he]
  exact det i j
end Q473Plus.Effect.Payload
