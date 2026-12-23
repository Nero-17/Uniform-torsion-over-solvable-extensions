import s09_2276_block_coords

namespace Q473.BlockLift2276
open scoped TensorProduct
open Matrix
noncomputable section

variable {O V L ι J : Type} [CommRing O] [IsDomain O]
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra O V]
  [Field L] [Algebra O L] [Algebra V L] [IsScalarTower O V L] [IsFractionRing V L]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {n : ℕ} {d : Fin n → ℕ}

private theorem trace_map_pair {A B I : Type} [CommRing A] [CommRing B]
    [Fintype I] [DecidableEq I] (f : A →+* B) (X Y : Matrix I I A) :
    f (trace (X * Y)) = trace (X.map f * Y.map f) := by
  rw [AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (map_mul f.mapMatrix X Y)

set_option maxHeartbeats 1600000 in
theorem block_traceid (R : Subalgebra O (Matrix ι ι O)) (b : Module.Basis J O R)
    (ψ : (L ⊗[O] R) ≃ₐ[L] Blocks d L)
    (j : (V ⊗[O] R) →ₐ[O] (L ⊗[O] R))
    (hj : ∀ (c : V) (r : R), j (c ⊗ₜ[O] r) = algebraMap V L c ⊗ₜ[O] r)
    (F : (V ⊗[O] R) →ₐ[V] Blocks d V)
    (hF : ∀ y i, (F y i).map (algebraMap V L) = ψ (j y) i)
    (ρL : L ⊗[O] R →ₐ[L] Matrix ι ι L)
    (hL : ∀ (c : L) (r : R) i k, ρL (c ⊗ₜ[O] r) i k = c * algebraMap O L (r.val i k))
    (σ : Blocks d L →ₐ[L] Matrix ι ι L) (hs : ∀ x, σ (ψ x) = ρL x)
    (m : Fin n → ℕ) (a : (Σ i, Fin (m i) × Fin (d i)) ≃ ι)
    (P Q : Matrix ι ι L) (qp : Q * P = 1)
    (cols : ∀ i k c X r, (P * σ X * Q) r (a ⟨i,k,c⟩) =
      ∑ t, if r = a ⟨i,k,t⟩ then X i t c else 0) :
    let w := fun r s : R => ∑ i, m i •
      trace (F ((1 : V) ⊗ₜ[O] r) i * F ((1 : V) ⊗ₜ[O] s) i)
    (∀ r s : R, algebraMap O V (trace (r.val * s.val)) = w r s) ∧
    algebraMap O V (Matrix.of fun u v => trace ((b u).val * (b v).val)).det =
      (Matrix.of fun u v => w (b u) (b v)).det := by
  intro w
  have tr (X : Blocks d L) : trace (σ X) = ∑ i, m i • trace (X i) := by
    have cyc : trace (P * σ X * Q) = trace (σ X) := by
      rw [trace_mul_cycle, qp, one_mul]
    rw [← cyc, Matrix.trace, ← Equiv.sum_comp a, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    have diag (k : Fin (m i)) (c : Fin (d i)) :
        (P * σ X * Q) (a ⟨i,k,c⟩) (a ⟨i,k,c⟩) = X i c c := by
      rw [cols, Finset.sum_eq_single c]
      · simp
      · intro t _ ht
        apply if_neg
        intro eq
        have he := a.injective eq
        have hct : c = t := by simpa using he
        exact ht hct.symm
      · simp
    simp only [Matrix.diag_apply, diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin] <;> rfl
  have ev (r : R) : ρL ((1 : L) ⊗ₜ[O] r) = r.val.map (algebraMap O L) := by
    ext i k
    rw [hL, one_mul, Matrix.map_apply]
  have pair (r s : R) : algebraMap O V (trace (r.val * s.val)) = w r s := by
    apply IsFractionRing.injective V L
    rw [← IsScalarTower.algebraMap_apply O V L, trace_map_pair, ← ev, ← ev,
      ← hs, ← hs, ← map_mul σ, tr]
    unfold w
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul, trace_map_pair, hF, hF, hj, hj, map_one] <;> rfl
  refine ⟨pair, ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext u v
  exact pair (b u) (b v)

end
end Q473.BlockLift2276
