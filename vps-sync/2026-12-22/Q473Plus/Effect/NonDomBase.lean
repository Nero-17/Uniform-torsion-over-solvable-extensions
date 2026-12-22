import Q473Plus.Effect.BaseChangeRank
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
variable {K : Type} [Field K] (F : GeometricFamily K)

noncomputable def imageBase : TopologicalSpace.Closeds F.B :=
  ⟨closure (Set.range F.π), isClosed_closure⟩

theorem imageBaseProper (hn : ¬ IsDominant F.π) :
    ((F.imageBase : Set F.B)ᶜ).Nonempty := by
  by_contra h
  apply hn
  constructor
  intro x
  by_contra hx
  exact h ⟨x,hx⟩

theorem imageBaseOccurs {k : ℕ} (hk : 0 < k) (h : F.occurs k) :
    (F.closedRebase F.imageBase).occurs k := by
  obtain ⟨b,hb,⟨s⟩⟩ := h
  apply F.closedRebaseOccurs F.imageBase hb _ s
  let x := s ⟨0,hk⟩
  apply subset_closure
  exact ⟨x.val (IsLocalRing.closedPoint K), by
    exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ F.B => f (IsLocalRing.closedPoint K)) x.property.1⟩

namespace Ranked
variable (A : Ranked K)
theorem imageBaseDim [IrreducibleSpace A.family.B] {d : ℕ}
    (dim : topologicalKrullDim A.family.B ≤ d) (hn : ¬ IsDominant A.family.π) :
    topologicalKrullDim (A.family.closedRebase A.family.imageBase).B < d := by
  refine lt_of_le_of_lt (A.family.closedRebaseDim _) ?_
  have h := complement_dim_lt dim A.family.imageBase.isClosed.isOpen_compl
    (A.family.imageBaseProper hn)
  rw [compl_compl] at h
  exact h

noncomputable def nonDomChild [IrreducibleSpace A.family.B] (d : ℕ) (eq : A.d = d+1)
    (dim : topologicalKrullDim A.family.B ≤ d) (hn : ¬ IsDominant A.family.π) :
    Smaller rank A := by
  let S := A.family.imageBase
  let G := A.family.closedRebase S
  refine ⟨⟨G,A.r,d,?_,?_⟩,Prod.Lex.right _ (show d < A.d by omega)⟩
  · exact lt_of_le_of_lt (topologicalKrullDim_subspace_le G.B G.base)
      (A.imageBaseDim dim hn)
  · intro b hb
    exact lt_of_le_of_lt (A.family.rebaseDim (vanishingIdeal S).subschemeι b)
      (A.fibre_dim ((vanishingIdeal S).subschemeι b) hb)

theorem nonDomChildOccurs [IrreducibleSpace A.family.B] (d : ℕ) (eq : A.d = d+1)
    (dim : topologicalKrullDim A.family.B ≤ d) (hn : ¬ IsDominant A.family.π)
    {k : ℕ} (hk : 0 < k) (h : A.family.occurs k) :
    (A.nonDomChild d eq dim hn).val.family.occurs k :=
  A.family.imageBaseOccurs hk h
#print axioms nonDomChildOccurs
#print axioms imageBaseDim
end Ranked
end Q473Plus.Effect.Payload.GeometricFamily
