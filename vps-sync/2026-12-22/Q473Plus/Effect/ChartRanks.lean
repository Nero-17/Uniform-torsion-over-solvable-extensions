import Q473Plus.Effect.BranchFiberDimension
import Q473Plus.Effect.AffineBothCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {k : Type} [Field k]
theorem chart_ranks (a : Ranked k) (B : GeometricFamily k) [IrreducibleSpace B.B]
    (T : B.X.Opens) (W : B.B.Opens) (le : T ≤ B.π ⁻¹ᵁ W)
    (ne : (W : Set B.B).Nonempty) {D n : ℕ}
    (dim : topologicalKrullDim B.B ≤ D) (hd : D < a.d) (hn : n < a.r)
    (all : ∀ b, topologicalKrullDim ↥(B.π ⁻¹' {b}) < a.r)
    (fib : ∀ b, topologicalKrullDim ↥((B.overHitComplement T W).π ⁻¹' {b}) < n) :
    ∃ (l r : Smaller rank a) (d : Ranked k),
      l.val.family = B.closedRebase ⟨(W : Set B.B)ᶜ,W.isOpen.isClosed_compl⟩ ∧
      r.val.family = B.overHitComplement T W ∧ d.family = B.openImage T W le ∧
      l.val.r = a.r ∧ l.val.d = D ∧ r.val.r = n ∧ r.val.d = D+1 ∧
      d.r = a.r ∧ d.d = a.d := by
  have bd : topologicalKrullDim B.B < a.d := lt_of_le_of_lt dim (by exact_mod_cast hd)
  let J : Ranked k := ⟨B,a.r,a.d,lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) bd,
    fun b _ => lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (all b)⟩
  let H := B.openImage T W le
  have bh : topologicalKrullDim H.B < a.d :=
    lt_of_le_of_lt (topologicalKrullDim_subspace_le _ (W : Set B.B)) bd
  let d : Ranked k := ⟨H,a.r,a.d,lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) bh,
    fun b _ => lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (B.openImage_fibre_dim T W le all b)⟩
  obtain ⟨l,r,hl,hr,lr,ld,rr,rd⟩ := both_children J B rfl T W ne dim hd hn fib
  exact ⟨⟨l.val,l.property⟩,⟨r.val,r.property⟩,d,hl,hr,rfl,lr,ld,rr,rd,rfl,rfl⟩
#print axioms chart_ranks
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
