import s09_2267_block_lattice

namespace Q473.ActualSandwich2281
open scoped TensorProduct
open Matrix Q473.BlockLattice2267

variable {O V L ι : Type} [CommRing O] [IsDomain O]
  [CommRing V] [IsDomain V] [ValuationRing V] [Field L]
  [Algebra O V] [Algebra O L] [Algebra V L] [IsScalarTower O V L]
  [IsFractionRing V L] [Fintype ι] [DecidableEq ι]
  {n : ℕ} {d : Fin n → ℕ}

set_option maxHeartbeats 1200000 in
theorem sandwich (R : Subalgebra O (Matrix ι ι O))
    (ρL : L ⊗[O] R →ₐ[L] Matrix ι ι L)
    (hL : ∀ (a : L) (r : R) i k, ρL (a ⊗ₜ[O] r) i k = a * algebraMap O L (r.val i k))
    (ψ : (L ⊗[O] R) ≃ₐ[L] Blocks d L)
    (σ : Blocks d L →ₐ[L] Matrix ι ι L)
    (j : (V ⊗[O] R) →ₐ[O] (L ⊗[O] R))
    (hs : ∀ x, σ (ψ x) = ρL x)
    (hj : ∀ (c : V) (r : R), j (c ⊗ₜ[O] r) = algebraMap V L c ⊗ₜ[O] r)
    (F : V ⊗[O] R →ₐ[V] Blocks d V)
    (hf : ∀ y i, (F y i).map (algebraMap V L) = ψ (j y) i)
    (δ : V) (clearDen : ∀ B : Blocks d V, ∃ y, F y = δ • B) :
    (∀ y i k, ρL (j y) i k ∈ Set.range (algebraMap V L)) ∧
    (∀ z : ι → L, (∀ i, z i ∈ Set.range (algebraMap V L)) → z ∈ Z d V σ) ∧
    (∀ z ∈ Z d V σ, ∀ i, (δ • z) i ∈ Set.range (algebraMap V L)) := by
  have integral (y : V ⊗[O] R) (i k : ι) :
      ρL (j y) i k ∈ Set.range (algebraMap V L) := by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul c r =>
      refine ⟨c * algebraMap O V (r.val i k), ?_⟩
      rw [hj, hL, map_mul, IsScalarTower.algebraMap_apply O V L (r.val i k)]
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add, map_add, Matrix.add_apply]⟩
  refine ⟨integral, ?_, ?_⟩
  · intro z hz
    choose c hc using hz
    have eq : (∑ k : ι, c k • (Pi.single k (1 : L) : ι → L)) = z := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [Algebra.smul_def, hc]
      · intro k _ hki
        simp [Pi.single_eq_of_ne (Ne.symm hki)]
      · simp
    rw [← eq]
    exact Submodule.sum_mem _ fun k _ =>
      (Z d V σ).smul_mem _ ((properties d V σ).2.1 k)
  · intro z hz
    unfold Z at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B,k,rfl⟩ := hx
      intro i
      obtain ⟨y,hy⟩ := clearDen B
      have hact : action d V σ (F y) = ρL (j y) := by
        change σ (fun a => (F y a).map (algebraMap V L)) = _
        rw [funext (hf y), hs]
      change (δ • (Q473.BlockLattice2267.col d V σ k B)) i ∈ _
      rw [← map_smul, ← hy]
      change (action d V σ (F y) *ᵥ Pi.single k 1) i ∈ _
      rw [hact, Matrix.mulVec_single_one]
      exact integral y i k
    | zero => intro i; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨a,ha⟩ := hx i
      obtain ⟨b,hb⟩ := hy i
      exact ⟨a + b, by rw [map_add, ha, hb, smul_add, Pi.add_apply]⟩
    | smul a x _ hx =>
      intro i
      obtain ⟨b,hb⟩ := hx i
      refine ⟨a * b, ?_⟩
      rw [map_mul, hb, smul_comm δ a x, Pi.smul_apply a, Algebra.smul_def a]

end Q473.ActualSandwich2281
