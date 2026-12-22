import Q473Plus.Effect.MatrixExists
import Q473Plus.Effect.MatrixTest
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}
def unitExists (one : R) (r : ℕ) (q : Query R ((Fin r × Fin r) ⊕ I)) : Query R I :=
  matrixExists r (.both
    (matrixExists r (.atom (matrixTest one (fun i j => Sum.inr (Sum.inl (i,j)))
      (fun i j => Sum.inl (i,j))))) q)

theorem unitExists_spec (c : R → k) (one : R) (hone : c one = 1)
    (q : Query R ((Fin r × Fin r) ⊕ I)) (x : I → Ω) :
    holds c (unitExists one r q) x ↔
    ∃ M : (Matrix (Fin r) (Fin r) Ω)ˣ, holds c q (Sum.elim (fun ij => M.val ij.1 ij.2) x) := by
  simp only [unitExists,matrixExists_spec,holds,matrixTest_spec c one hone,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨M,⟨N,h⟩,hm⟩
    change M * N = 1 at h
    exact ⟨⟨M,N,h,mul_eq_one_comm.mp h⟩,hm⟩
  · rintro ⟨M,hm⟩
    exact ⟨M.val,⟨M.inv,M.val_inv⟩,hm⟩
end Q473Plus.Effect.Atlas.Query
