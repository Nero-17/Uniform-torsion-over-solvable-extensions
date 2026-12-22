import Q473Plus.Effect.ThreePieces
import Q473Plus.Effect.PieceTransport
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry
variable {K : Type} [Field K]

noncomputable def hitComplementChild (A : Ranked K) (F : GeometricFamily K)
    (U : F.X.Opens) (V : F.B.Opens) {d r : ℕ}
    (dim : topologicalKrullDim F.B ≤ d) (hr : r < A.r)
    (fib : ∀ b, topologicalKrullDim ↥((F.overHitComplement U V).π ⁻¹' {b}) < r) :
    Smaller rank A := by
  refine ⟨⟨F.overHitComplement U V,r,d+1,?_,?_⟩,Prod.Lex.left _ _ hr⟩
  · have bd : topologicalKrullDim (F.overHitComplement U V).B ≤ d :=
      (topologicalKrullDim_subspace_le _ (V : Set F.B)).trans dim
    exact lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _)
      (lt_of_le_of_lt bd (by exact_mod_cast Nat.lt_succ_self d))
  · exact fun b _ => lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (fib b)

theorem handles.hitComplement {P : Ranked K → Prop} (a : Subtype P)
    (F : GeometricFamily K) (U : F.X.Opens) (V : F.B.Opens) {d r : ℕ}
    (dim : topologicalKrullDim F.B ≤ d) (hr : r < a.val.r)
    (fib : ∀ b, topologicalKrullDim ↥((F.overHitComplement U V).π ⁻¹' {b}) < r)
    (good : P (a.val.hitComplementChild F U V dim hr fib).val) :
    handles a (F.overHitComplement U V)
      (.recurse ⟨⟨(a.val.hitComplementChild F U V dim hr fib).val,good⟩,
        (a.val.hitComplementChild F U V dim hr fib).property⟩) :=
  fun _ occ => .recurse (Or.inr occ)

#print axioms handles.hitComplement
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
