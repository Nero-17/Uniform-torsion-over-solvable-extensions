import AtlasAnyClosed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type} [Field K]

theorem atlasIntegralBase (a : Ranked K) (S : Closeds a.family.B)
    (irr : IsIrreducible (S : Set ↥a.family.B)) :
    IsIntegral (a.family.closedRebase S).B := by
  let j := (vanishingIdeal S).subschemeι
  have hr : IsIrreducible (Set.range j) := by
    unfold j
    rw [range_subschemeι,coe_support_vanishingIdeal]
    exact irr
  haveI : IrreducibleSpace (vanishingIdeal S).subscheme :=
    j.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
      (isIrreducible_iff_irreducibleSpace.mp hr)
  haveI := vanishingSubscheme_reduced S
  exact isIntegral_of_irreducibleSpace_of_isReduced (vanishingIdeal S).subscheme

theorem atlasClosedCover (a : Ranked K) [NoetherianSpace a.family.B]
    (good : a.family.FibreAt ℂ) :
    ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Closeds a.family.B) (b : ι → Ranked K),
      (∀ i, (Z i : Set ↥a.family.B) ⊆ closure a.family.base) ∧
      (∀ x ∈ a.family.base, ∃ i, x ∈ Z i) ∧
      (∀ i, (b i).family = a.family.closedRebase (Z i) ∧
        (b i).r = a.r ∧ (b i).d = a.d ∧ (b i).family.FibreAt ℂ ∧
        IsIntegral (b i).family.B) ∧
      ∀ n, a.family.occurs n → ∃ i, (b i).family.occurs n := by
  classical
  let C := closure a.family.base
  let ι := ↥(irreducibleComponents ↥C)
  letI : Fintype ι := NoetherianSpace.finite_irreducibleComponents.fintype
  have cl : IsClosed C := isClosed_closure
  let Z : ι → Closeds a.family.B := fun i =>
    ⟨Subtype.val '' i.val,cl.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents i.val i.property)⟩
  have irr (i : ι) : IsIrreducible (Z i : Set ↥a.family.B) :=
    i.property.1.image _ continuous_subtype_val.continuousOn
  have cov (x : a.family.B) (hx : x ∈ a.family.base) : ∃ i, x ∈ Z i := by
    let y : ↥C := ⟨x,subset_closure hx⟩
    exact ⟨⟨irreducibleComponent y,irreducibleComponent_mem_irreducibleComponents y⟩,
      y,mem_irreducibleComponent,rfl⟩
  choose b eq hr hd gb red lift using (fun i => atlasAnyClosed a (Z i) good)
  refine ⟨ι,inferInstance,Z,b,?_,cov,?_,?_⟩
  · rintro i _ ⟨x,_,rfl⟩
    exact x.property
  · intro i
    refine ⟨eq i,hr i,hd i,gb i,?_⟩
    rw [eq i]
    exact atlasIntegralBase a (Z i) (irr i)
  · rintro n ⟨x,hx,⟨e⟩⟩
    obtain ⟨i,hi⟩ := cov _ hx.2
    exact ⟨i,lift i n ⟨x,⟨hx.1,hx.2,hi⟩,⟨e⟩⟩⟩

#print axioms atlasClosedCover
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
