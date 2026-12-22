import Q473Plus.Effect.EffectiveLattices
namespace Q473Plus.Effect.RankTables
open Matrix Module MulOpposite
open scoped TensorProduct
variable {k : ℕ} {R : Type} [Ring R]

def oppositeLatticeTable (c : ProductTable k) : ProductTable k := fun i t j => c j t i

theorem effective_right_lattices (cube : CubeMinimaReference)
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)]
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ j i, b j * b i = ∑ t, c j t i • b t)
    {n r : ℕ} (hr : r ≤ n) (L : Type*) [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (hL : Nonempty (L ≃+ (Fin r → ℤ))) :
    ∃ A : Finset (Actions k r), ActionBlock.block A ∈ latticeList (oppositeLatticeTable c) n ∧
      ∃ Y ∈ (ActionBlock.block A).actions, ∃ E : L ≃+ (Fin r → ℤ),
        ∀ i x, E (op (b i) • x) = Y i *ᵥ E x := by
  let _ : Module.Free ℤ R := Module.Free.of_basis b
  let B := b.map (opLinearEquiv ℤ)
  have eq (i : Fin k) : B i = op (b i) := by simp [B]
  have mult (j i : Fin k) : B j * B i = ∑ t, oppositeLatticeTable c j t i • B t := by
    apply unop_injective
    simpa [eq,oppositeLatticeTable,-zsmul_eq_mul] using hc i j
  have reg (x : Rᵐᵒᵖ) : ∃ (y : Rᵐᵒᵖ) (m : ℕ), 0 < m ∧ x*y*x = m • x := by
    obtain ⟨y,m,h,e⟩ := sandwich_order x.unop
    exact ⟨op y,m,h,unop_injective (by simpa [← mul_assoc,-nsmul_eq_mul] using e)⟩
  simpa only [eq] using latticeList_complete cube B reg (oppositeLatticeTable c) mult hr L hL
end Q473Plus.Effect.RankTables
