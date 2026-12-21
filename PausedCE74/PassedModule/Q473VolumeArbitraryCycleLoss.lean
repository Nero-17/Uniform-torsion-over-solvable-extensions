import Q473VolumePermutationCycles
import Q473VolumeGroupedCycles
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_arbitrary_cycle_loss {J P : Type} [Group P]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0)) :
    ∃ (C : ℕ → J → Type) (_ : ∀ n i, Fintype (C n i))
      (e : ∀ n i, C n i → ℕ) (_ : ∀ n i c, NeZero (e n i c))
      (E : ∀ n i, (Σ c, Fin (e n i c) × Fin 1) ≃ D n),
      (∀ n i c j k, σ n i (E n i ⟨c,j,k⟩) = E n i ⟨c,j+1,k⟩) ∧
      (∀ i, Tendsto (fun n =>
        ((∑ c ∈ discMarked (ρ i) (eps i) (e n i), e n i c : ℕ) : ℝ) /
          Fintype.card (D n)) atTop (𝓝 0)) ∧
      (∀ n i, Fintype.card (D n) = ∑ c, e n i c) := by
  choose C fin e nz E prop using fun n i => volume_permutation_actual_cycles (σ n i)
  letI : ∀ n i, Fintype (C n i) := fin
  letI : ∀ n i c, NeZero (e n i c) := nz
  let cycles : ∀ n i, (Σ c, Fin 1 × Fin (e n i c)) ≃ D n :=
    fun n i => (Equiv.sigmaCongrRight (fun c => Equiv.prodComm (Fin 1)
      (Fin (e n i c)))).trans (E n i)
  have h := volume_grouped_cycle_mass (C := C) ρ eps pos σ null e
    (fun _ _ _ => 1) (fun _ _ _ => Fin 1) (fun _ _ _ => by simp) cycles
    (fun n i c a j => (prop n i).1 c j a)
  refine ⟨C, fin, e, nz, E, fun n i => (prop n i).1, ?_, ?_⟩
  · simpa only [Nat.mul_one] using h.2.1
  · simpa only [Nat.mul_one] using h.2.2

end Q473Plus.Cad
