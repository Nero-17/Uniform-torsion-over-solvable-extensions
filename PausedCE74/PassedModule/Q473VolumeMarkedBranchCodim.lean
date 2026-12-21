import Q473VolumeBranchSectionSum
import Q473VolumeBranchSumCodim
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_marked_branch_codim {I : Type} (marked : Finset I)
    (r : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ) (e deg : I → ℕ)
    (A : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, FiniteDimensional ℂ (A k)]
    (V : ↥marked → ℕ → ℕ → Type)
    [∀ i j k, AddCommGroup (V i j k)] [∀ i j k, Module ℂ (V i j k)]
    [∀ i j k, FiniteDimensional ℂ (V i j k)]
    (res : ∀ k (i : ↥marked), A k →ₗ[ℂ] V i (e i.val) k)
    (empty : ∀ i, ∀ᶠ k in atTop, finrank ℂ (V i 0 k) = 0)
    (err : ↥marked → ℕ → Polynomial ℝ)
    (low : ∀ i : ↥marked, ∀ j < e i.val, (err i j).degree < (r : WithBot ℕ))
    (jump : ∀ i : ↥marked, ∀ j < e i.val, ∀ᶠ k in atTop,
      (finrank ℂ (V i (j+1) k) : ℝ) - (finrank ℂ (V i j k) : ℝ) =
        (deg i.val : ℝ) * q.eval (m k : ℝ) + (err i j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (A k) : ℝ) -
        (finrank ℂ (LinearMap.ker (LinearMap.pi (res k))) : ℝ) ≤
        ((∑ i ∈ marked, e i * deg i : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  classical
  have mass : (∑ i : ↥marked, e i.val * deg i.val) = ∑ i ∈ marked, e i * deg i := by
    exact Finset.sum_attach marked (fun i => e i * deg i)
  rw [← mass]
  exact volume_branch_sum_codim r q m (fun i : ↥marked => e i.val)
    (fun i => deg i.val) A (fun i => V i (e i.val)) res
    (fun i => volume_branch_section_sum r (e i.val) (deg i.val) q m (V i)
      (empty i) (err i) (low i) (jump i))

#print axioms volume_marked_branch_codim
end Q473Plus.Cad
