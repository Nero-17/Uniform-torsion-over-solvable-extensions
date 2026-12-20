import Q473Plus.Effect.EffectiveLattices

namespace Q473Plus.Effect.RankTables.UnitSearch
open Matrix Module
variable {k : ℕ} {R : Type} [Ring R]

def candidate (k n : ℕ) : Fin k → ℤ :=
  (Encodable.decode (α := Fin k → ℤ) n).getD 0

def test (c : ProductTable k) (n : ℕ) : Bool :=
  decide ((∑ j, candidate k n j • (Matrix.of (c j) : Matrix (Fin k) (Fin k) ℤ)) = 1)

theorem test_iff (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ j i, b j * b i = ∑ t, c j t i • b t) (n : ℕ) :
    test c n = true ↔ (∑ j, candidate k n j • b j) = 1 := by
  let ρ := Algebra.leftMulMatrix b
  have hρ (j : Fin k) : ρ (b j) = Matrix.of (c j) := by
    ext u i
    unfold ρ
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change b.repr (b j * b i) u = c j u i
    rw [hc]
    simp [-zsmul_eq_mul, Finsupp.single_apply]
  rw [test, decide_eq_true_eq, ← (Algebra.leftMulMatrix_injective b).eq_iff]
  change _ ↔ ρ (∑ j, candidate k n j • b j) = ρ 1
  simp only [map_sum, map_zsmul, hρ, map_one]

theorem terminates (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ j i, b j * b i = ∑ t, c j t i • b t) :
    ∃ n, test c n = true := by
  refine ⟨Encodable.encode (fun j : Fin k => b.repr 1 j), ?_⟩
  rw [test_iff b c hc]
  simpa only [candidate, Encodable.encodek, Option.getD_some] using b.sum_repr (1 : R)

def coordinates (c : ProductTable k) (h : ∃ n, test c n = true) : Fin k → ℤ :=
  candidate k (Nat.find h)

theorem coordinates_spec (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ j i, b j * b i = ∑ t, c j t i • b t) (h : ∃ n, test c n = true) :
    (∑ j, coordinates c h j • b j) = 1 :=
  (test_iff b c hc (Nat.find h)).mp (Nat.find_spec h)

end Q473Plus.Effect.RankTables.UnitSearch
