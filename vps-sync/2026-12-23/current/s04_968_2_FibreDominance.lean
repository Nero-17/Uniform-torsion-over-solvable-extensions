import s04_968_2_conditional
import Mathlib

open AlgebraicGeometry CategoryTheory Set Topology TopologicalSpace Order
namespace Q473Plus.CE74.Spread968
noncomputable section
set_option maxHeartbeats 900000

variable {T : Type*} [TopologicalSpace T] {r : ℕ}

private theorem shrink_irr (A : IrreducibleCloseds T) (C : Set T)
    (h : (A : Set T) ⊆ C) :
    IsIrreducible ((Subtype.val : C → T) ⁻¹' (A : Set T)) := by
  letI : IrreducibleSpace ↥(A : Set T) :=
    isIrreducible_iff_irreducibleSpace.mp A.isIrreducible
  let j : ↥(A : Set T) → C := Set.inclusion h
  have e : j '' Set.univ = (Subtype.val : C → T) ⁻¹' (A : Set T) := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val,hx⟩,Set.mem_univ _,Subtype.ext rfl⟩
  rw [← e]
  exact (IrreducibleSpace.isIrreducible_univ _).image j
    (IsEmbedding.inclusion h).continuous.continuousOn

theorem dim_of_pure_components [Nonempty T]
    (pureDim : ∀ C ∈ irreducibleComponents T, topologicalKrullDim C = r) :
    topologicalKrullDim T = r := by
  classical
  apply le_antisymm
  · unfold topologicalKrullDim
    refine iSup_le fun l => ?_
    obtain ⟨C,hC,hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (l.last : Set T) l.last.isIrreducible
    have sub (i : Fin (l.length + 1)) : (l i : Set T) ⊆ C :=
      Set.Subset.trans (show l i ≤ l.last from l.monotone (Fin.le_last i)) hsub
    let f : Fin (l.length + 1) → IrreducibleCloseds C := fun i =>
      { carrier := Subtype.val ⁻¹' (l i : Set T)
        isClosed' := (l i).isClosed.preimage continuous_subtype_val
        isIrreducible' := shrink_irr (l i) C (sub i) }
    have hf : StrictMono f := by
      intro i j hij
      have h := l.strictMono hij
      refine lt_of_le_not_ge (show f i ≤ f j from Set.preimage_mono h.le) ?_
      intro rev
      apply h.not_ge
      change (l j : Set T) ⊆ (l i : Set T)
      intro x hx
      exact (show (f j : Set C) ⊆ (f i : Set C) from rev)
        (show (⟨x,sub j hx⟩ : C) ∈ f j from hx)
    let q := LTSeries.mk l.length f hf
    exact (LTSeries.length_le_krullDim q).trans (pureDim C hC).le
  · let x := Classical.arbitrary T
    exact (pureDim _ (irreducibleComponent_mem_irreducibleComponents x)).symm.le.trans
      (topologicalKrullDim_subspace_le _ _)

theorem dense_of_small_complement (V : Set T) (ho : IsOpen V)
    (pureDim : ∀ C ∈ irreducibleComponents T, topologicalKrullDim C = r)
    (small : topologicalKrullDim ↥(Vᶜ : Set T) < r) : Dense V := by
  intro x
  let C := irreducibleComponent x
  have hC : C ∈ irreducibleComponents T := irreducibleComponent_mem_irreducibleComponents x
  have hit : (C ∩ V).Nonempty := by
    by_contra hn
    have sub : C ⊆ Vᶜ := fun y hy hv => hn ⟨y,hy,hv⟩
    exact small.not_ge ((pureDim C hC).symm.le.trans
      (IsEmbedding.inclusion sub).isInducing.topologicalKrullDim_le)
  apply mem_closure_iff.mpr
  intro W hw hx
  obtain ⟨z,_,hz,hv⟩ := hC.1.isPreirreducible W V hw ho
    ⟨x,mem_irreducibleComponent,hx⟩ hit
  exact ⟨z,hz,hv⟩

variable {H U X : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i]

theorem dominant_of_pure_components
    (pureDim : ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = r)
    (small : topologicalKrullDim ↥((Set.range i)ᶜ : Set X) < r) : IsDominant i :=
  ⟨dense_of_small_complement _ i.isOpenMap.isOpen_range pureDim small⟩

theorem geometricFibreFromComponents [IsReduced X] [QuasiCompact i]
    {K : Type} [Field K] (p : X ⟶ Spec (CommRingCat.of K))
    (e : H ≅ U) (q : H ⟶ Spec (CommRingCat.of K))
    [GeometricallyIntegral q] (hcomm : e.hom ≫ i ≫ p = q)
    (pureDim : ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = r)
    (small : topologicalKrullDim ↥((Set.range i)ᶜ : Set X) < r) :
    GeometricallyIntegral p := by
  letI := dominant_of_pure_components i pureDim small
  exact geometricFibreOfHypersurfaceOpen p i e q hcomm

#print axioms dim_of_pure_components
#print axioms geometricFibreFromComponents
end
end Q473Plus.CE74.Spread968