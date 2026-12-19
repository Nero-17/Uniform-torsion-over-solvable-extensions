import Q473Plus.Effect.MatrixTest
import Q473Plus.Effect.MoveQuery
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p t : ℕ}

def tupleTransform (one : R) (i : Fin t × Fin r) :
    Formula R ((Fin t × Fin r) ⊕ (Fin r × Fin r) ⊕ Fin p ⊕ Fin p) :=
  matrixSum one fun j => .mul (.var (.inr (.inl (i.2,j)))) (.var (.inl (i.1,j)))

def actTuple (M : Matrix (Fin r) (Fin r) Ω) (z : Fin t × Fin r → Ω) (i : Fin t × Fin r) :=
  M.mulVec (fun j => z (i.1,j)) i.2

theorem tupleTransform_spec (c : R → k) (one : R) (M : Matrix (Fin r) (Fin r) Ω)
    (x y : Fin p → Ω) (z : Fin t × Fin r → Ω) (i : Fin t × Fin r) :
    aeval (Sum.elim z (Sum.elim (fun ij => M ij.1 ij.2) (Sum.elim x y)))
      ((tupleTransform one i).poly c) = actTuple M z i := by
  simp [tupleTransform,matrixSum_spec,Formula.poly,actTuple,Matrix.mulVec,dotProduct]

def allTuple {I : Type} (t r : ℕ) (q : Query R ((Fin t × Fin r) ⊕ I)) : Query R I :=
  .all (t*r) (rename (Sum.map finProdFinEquiv id) q)

theorem allTuple_spec {I : Type} (c : R → k) (q : Query R ((Fin t × Fin r) ⊕ I)) (x : I → Ω) :
    holds c (allTuple t r q) x ↔ ∀ z, holds c q (Sum.elim z x) := by
  simp only [allTuple,holds,holds_rename]
  constructor
  · intro h z
    specialize h (z ∘ finProdFinEquiv.symm)
    convert h using 1
    funext i
    cases i <;> simp only [Function.comp_apply,Sum.map_inl,Sum.map_inr,Sum.elim_inl,
      Sum.elim_inr,Equiv.symm_apply_apply,id_eq]
  · intro h z
    specialize h (z ∘ finProdFinEquiv)
    convert h using 1
    funext i
    cases i <;> rfl
end Q473Plus.Effect.Atlas.Query
