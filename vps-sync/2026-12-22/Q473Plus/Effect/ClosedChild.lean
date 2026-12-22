import Q473Plus.Effect.BaseChangeRank
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
variable {K : Type} [Field K] (a : Ranked K) (V : a.family.B.Opens)

noncomputable def closedOpenChild [IrreducibleSpace a.family.B] (d : ℕ)
    (lt : d < a.d) (dim : topologicalKrullDim a.family.B ≤ d)
    (ne : (V : Set a.family.B).Nonempty) : Smaller rank a := by
  let S : TopologicalSpace.Closeds a.family.B := ⟨(V : Set a.family.B)ᶜ,V.isOpen.isClosed_compl⟩
  let G := a.family.closedRebase S
  refine ⟨⟨G,a.r,d,?_,?_⟩,Prod.Lex.right _ lt⟩
  · exact lt_of_le_of_lt (topologicalKrullDim_subspace_le G.B G.base)
      (lt_of_le_of_lt (a.family.closedRebaseDim S) (complement_dim_lt dim V.isOpen ne))
  · intro b hb
    exact lt_of_le_of_lt (a.family.rebaseDim (vanishingIdeal S).subschemeι b)
      (a.fibre_dim ((vanishingIdeal S).subschemeι b) hb)

theorem closedOpenChild_family [IrreducibleSpace a.family.B] (d : ℕ)
    (lt : d < a.d) (dim : topologicalKrullDim a.family.B ≤ d)
    (ne : (V : Set a.family.B).Nonempty) :
    (a.closedOpenChild V d lt dim ne).val.family =
      a.family.closedRebase ⟨(V : Set a.family.B)ᶜ,V.isOpen.isClosed_compl⟩ := rfl
#print axioms closedOpenChild
#print axioms closedOpenChild_family
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
