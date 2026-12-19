import Mathlib

namespace Q473Plus.Lie.Primes
theorem trace_natAbs_le_of_eigen {n B : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ z : ℂ, ∀ v : Fin n → ℂ, v ≠ 0 →
      ((Int.castRingHom ℂ).mapMatrix M).mulVec v = z • v → ‖z‖ ≤ (B : ℝ)) :
    M.trace.natAbs ≤ n * B := by
  let A := (Int.castRingHom ℂ).mapMatrix M
  have ht : A.trace = (M.trace : ℂ) := by
    simp [A, Matrix.trace, Matrix.diag]
  have hcard : A.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hb : ‖(M.trace : ℂ)‖ ≤ (n : ℝ) * B := by
    rw [← ht, Matrix.trace_eq_sum_roots_charpoly]
    apply (norm_multiset_sum_le _).trans
    have hbound := Multiset.sum_le_card_nsmul (A.charpoly.roots.map (fun z => ‖z‖)) (B : ℝ)
    rw [Multiset.card_map, hcard, nsmul_eq_mul] at hbound
    apply hbound
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have he : Module.End.HasEigenvalue A.toLin' z := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact Polynomial.isRoot_of_mem_roots hz
    obtain ⟨v, hv, hn⟩ := he.exists_hasEigenvector
    exact h z v hn (Module.End.mem_eigenspace_iff.mp hv)
  rw [Complex.norm_intCast] at hb
  have hh : |M.trace| ≤ ((n * B : ℕ) : ℤ) := by exact_mod_cast hb
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh
end Q473Plus.Lie.Primes
