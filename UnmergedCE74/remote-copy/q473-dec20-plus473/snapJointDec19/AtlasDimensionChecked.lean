import AtlasDimensionKernel
import Q473Plus.Effect.DimensionAtlasCheck
import Q473Plus.Effect.AllChartGenerates
import Q473Plus.Effect.AssignmentGate

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas TopologicalSpace Order
attribute [local instance] specializationOrder
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem markedChartHom {L A : Type} [Field L] [DecidableEq L] [Encodable L]
    [CommRing A] [Algebra L A] {b : ℕ} (r : Fin b → A)
    (span : Algebra.adjoin L (Set.range r) = ⊤)
    (E : List (Formula L (Fin b))) (rel : relations r E)
    (x : Fin b → L) (hx : ∀ p ∈ E, chartExpression x p = 0) :
    ∃ f : A →ₐ[L] L, ∀ k, f (r k) = x k := by
  exact (algebra_assignment r span E rel x).mp hx

theorem markedPair_dimension {L Ω : Type} [Field L] [NumberField L]
    [Encodable L] [DecidableEq L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    {b : ℕ} (solve : Query L Empty → Bool) (ref : Atlas.Query.SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (H : Fin b → List (Formula L (Fin b))) (ticket : ℕ)
    (pass : equationAtlasCheck solve H ticket = true)
    (j : Fin b) (hj : j ∈ liveIndices H) (x y : Fin b → L)
    (hx : ∀ p ∈ H j, chartExpression x p = 0)
    (hy : ∀ p ∈ H j, chartExpression y p = 0)
    (i : Fin b) (hne : x i ≠ y i) :
    ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim := by
  classical
  obtain ⟨integ,sm,pr,cl,all⟩ := equation_atlas_checked solve ref correct H ticket pass
  let t := equationBase H
  let g := equationCoordinates H
  let U := g ⁻¹ᵁ coordOpen j
  have ne : Nonempty U := (liveIndices_spec t g (Equiv.refl _) H all j).mp hj
  letI := (baseRing t U).toAlgebra
  have au : IsAffineOpen U := projective_affine g t ⟨j,ne⟩
  let r : Fin b → Γ(equationTarget H,U) := fun l => g.app _ (coordRatio l j)
  have span : Algebra.adjoin L (Set.range r) = ⊤ := all_chart_generates t g (Equiv.refl _) j
  obtain ⟨f,hf⟩ := markedChartHom r span (H j) (all j) x hx
  obtain ⟨k,hk⟩ := markedChartHom r span (H j) (all j) y hy
  have diff : f ≠ k := by
    intro e
    exact hne ((hf i).symm.trans ((DFunLike.congr_fun e (r i)).trans (hk i)))
  haveI : Nontrivial (Spec (CommRingCat.of Γ(equationTarget H,U))) :=
    Q473Plus.atlas_nontrivial_spec f k diff
  haveI : Nontrivial (equationTarget H) := au.fromSpec.isOpenEmbedding.injective.nontrivial
  obtain ⟨dim,eq,_⟩ := function_field_dimension (equationBase H)
  have positive : 0 < topologicalKrullDim (equationTarget H) := by
    unfold topologicalKrullDim
    rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := equationTarget H)), Order.krullDim_pos_iff]
    obtain ⟨u,hu⟩ := exists_ne (genericPoint (equationTarget H))
    exact ⟨u,genericPoint _,lt_of_le_of_ne (genericPoint_specializes u) hu⟩
  rw [eq] at positive
  refine ⟨dim,Nat.pos_of_ne_zero ?_,eq⟩
  intro e
  subst dim
  simp at positive

#print axioms markedPair_dimension
end Q473Plus.Effect.Payload
