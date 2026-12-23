import s09_2276_block_coords

namespace Q473.BlockLift2276
open scoped TensorProduct Matrix

variable {O V E R : Type} [CommRing O] [IsDomain O]
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra O V]
  [Field E] [Algebra O E] [Algebra V E] [IsScalarTower O V E] [IsFractionRing V E]
  [Ring R] [Algebra O R] [Module.Free O R] [Module.Finite O R]
  {n : ℕ} {d : Fin n → ℕ} {J I : Type} [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

theorem block_clear (ψ : (E ⊗[O] R) ≃ₐ[E] Blocks d E)
    (j : (V ⊗[O] R) →ₐ[O] (E ⊗[O] R))
    (b : Module.Basis J O R) (F : (V ⊗[O] R) →ₐ[V] Blocks d V)
    (e : J ≃ Entry d)
    (hF : ∀ y i, (F y i).map (algebraMap V E) = ψ (j y) i)
    (σ : Blocks d E →ₐ[E] Matrix I I E)
    (ρ : (E ⊗[O] R) →ₐ[E] Matrix I I E)
    (act : ∀ x, σ (ψ x) = ρ x) :
    let P := LinearMap.toMatrix (b.baseChange V) (entryBasis V e) F.toLinearMap
    ∀ B : Blocks d V, ∃ y : V ⊗[O] R, F y = P.det • B ∧
      ρ (j y) = algebraMap V E P.det • σ (fun i => (B i).map (algebraMap V E)) := by
  intro P B
  let s := b.baseChange V
  let t := entryBasis V e
  let y := s.equivFun.symm (P.adjugate *ᵥ t.equivFun B)
  have hy : F y = P.det • B := by
    apply t.equivFun.injective
    have hm : P *ᵥ s.equivFun y = t.equivFun (F y) :=
      LinearMap.toMatrix_mulVec_repr s t F.toLinearMap y
    rw [← hm, map_smul]
    unfold y
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨y, hy, ?_⟩
  have hψ : ψ (j y) = algebraMap V E P.det •
      (fun i => (B i).map (algebraMap V E) : Blocks d E) := by
    funext i
    rw [← hF y i, hy]
    ext a c
    change algebraMap V E (P.det * B i a c) =
      algebraMap V E P.det * algebraMap V E (B i a c)
    exact map_mul _ _ _
  rw [← act, hψ, map_smul]

end Q473.BlockLift2276
