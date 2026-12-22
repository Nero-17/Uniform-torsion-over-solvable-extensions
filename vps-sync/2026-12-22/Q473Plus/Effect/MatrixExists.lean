import Q473Plus.Effect.CheckOrbit
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def matrixExists (r : ℕ) (q : Query R ((Fin r × Fin r) ⊕ I)) : Query R I :=
  .some (r*r) (rename (Sum.map finProdFinEquiv id) q)

theorem matrixExists_spec (c : R → k) (q : Query R ((Fin r × Fin r) ⊕ I)) (x : I → Ω) :
    holds c (matrixExists r q) x ↔
    ∃ M : Matrix (Fin r) (Fin r) Ω, holds c q (Sum.elim (fun ij => M ij.1 ij.2) x) := by
  simp only [matrixExists,holds,holds_rename]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨Matrix.of (fun i j => y (finProdFinEquiv (i,j))),?_⟩
    convert hy using 1
    funext z
    cases z <;> rfl
  · rintro ⟨M,hM⟩
    refine ⟨fun z => M (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2,?_⟩
    convert hM using 1
    funext z
    cases z <;> simp only [Function.comp_apply,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,Equiv.symm_apply_apply,id_eq]

end Q473Plus.Effect.Atlas.Query
