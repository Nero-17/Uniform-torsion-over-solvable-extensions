import MinorDetect68
import FiniteActual73
namespace Q473Plus.Lie.Grid.Model
open Matrix
variable {p d : ℕ} [Fact p.Prime]
theorem minor_finite90 {T : Type} [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T] (ι : Mat d p →+* T) (U : Subgroup (Mat d p)ˣ) (cont : Continuous ι)
    (A : Fin d → Mat d p) (row : Fin d → Fin d)
    (mem : ∀ i, A i ∈ actualLogLattice ι U)
    (nz : (Matrix.of fun i j => A i (row i) j).det ≠ 0) :
    ∃ (n : ℕ) (r : Fin n → Mat d p), Set.range r ⊆ actualGenerators68 ι U ∧ Submodule.span ℤ_[p] (Set.range r) = actualLogLattice ι U ∧ ∀ x : Fin d → ℤ_[p], (∀ i, r i *ᵥ x = 0) → x = 0 := by
  obtain ⟨n,r,sub,gen,_⟩ := finite_actual73 ι U cont
  refine ⟨n,r,sub,gen,?_⟩
  intro x ann
  apply minor_none68 (↑(actualLogLattice ι U) : Set (Mat d p)) A row mem nz x
  intro X hx
  change X ∈ actualLogLattice ι U at hx
  rw [← gen] at hx
  induction hx using Submodule.span_induction with
  | mem Y hY => obtain ⟨i,rfl⟩ := hY; exact ann i
  | zero => simp
  | add Y Z _ _ hy hz => rw [Matrix.add_mulVec, hy, hz, add_zero]
  | smul c Y _ hy => rw [Matrix.smul_mulVec, hy, smul_zero]
end Q473Plus.Lie.Grid.Model
