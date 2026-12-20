import Lattices473Join

namespace Q473Plus.Effect.RankTables
open Matrix Module MulOpposite
open scoped TensorProduct
variable {k r n : ℕ} {R : Type} [Ring R]

theorem retained_lattices (cube : CubeMinimaReference)
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)]
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    (hr : r ≤ n) (L : Type*) [AddCommGroup L] [Module R L]
    (hL : Nonempty (L ≃+ (Fin r → ℤ))) :
    ∃ A : Finset (Actions k r), ActionBlock.block A ∈ latticeList c n ∧
      ∃ Y ∈ retained c (UnitSearch.terminates b c hc) A, ∃ E : L ≃+ (Fin r → ℤ),
        ∀ i x, E (b i • x) = Y i *ᵥ E x := by
  let _ : Module.Free ℤ R := Module.Free.of_basis b
  exact retained_complete cube b sandwich_order c hc hr L hL

theorem retained_right_lattices (cube : CubeMinimaReference)
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)]
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    (hr : r ≤ n) (L : Type*) [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (hL : Nonempty (L ≃+ (Fin r → ℤ))) :
    ∃ h : ∃ m, UnitSearch.test (oppositeLatticeTable c) m = true,
    ∃ A : Finset (Actions k r), ActionBlock.block A ∈ latticeList (oppositeLatticeTable c) n ∧
      ∃ Y ∈ retained (oppositeLatticeTable c) h A, ∃ E : L ≃+ (Fin r → ℤ),
        ∀ i x, E (op (b i) • x) = Y i *ᵥ E x := by
  let _ : Module.Free ℤ R := Module.Free.of_basis b
  let B := b.map (opLinearEquiv ℤ)
  have eq (i : Fin k) : B i = op (b i) := by simp [B]
  have mult (j i : Fin k) : B j * B i = ∑ t, oppositeLatticeTable c j t i • B t := by
    apply unop_injective
    simpa [eq,oppositeLatticeTable,-zsmul_eq_mul] using hc i j
  have reg (x : Rᵐᵒᵖ) : ∃ (y : Rᵐᵒᵖ) (m : ℕ), 0 < m ∧ x*y*x = m • x := by
    obtain ⟨y,m,hm,e⟩ := sandwich_order x.unop
    exact ⟨op y,m,hm,unop_injective (by simpa [← mul_assoc,-nsmul_eq_mul] using e)⟩
  refine ⟨UnitSearch.terminates B _ mult, ?_⟩
  simpa only [eq] using retained_complete cube B reg (oppositeLatticeTable c) mult hr L hL

end Q473Plus.Effect.RankTables
