import Q473VolumeMarkedResidueMass
import Q473VolumeGroupedCycles
import Q473VolumeCenterCycleGlue

open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier Module
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_marked_residue_limit {K G : Type} [Field K] [CharZero K] [Group G]
    {D C : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    [∀ n, Fintype (C n)] (ρ : G) (eps : ℝ) (pos : 0 < eps)
    (σ : ∀ n, Equiv.Perm (D n))
    (null : ∀ k : ℕ, 0 < k → ρ ^ k ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    (P : ∀ n, C n → Type) [∀ n c, Fintype (P n c)]
    (e N : ∀ n, C n → ℕ) [∀ n c, NeZero (e n c)]
    (center : ∀ n, D n → Σ c, P n c)
    (chart : ∀ n c (p : P n c), Fin (e n c) ≃ {s // center n s = ⟨c,p⟩})
    (turn : ∀ n c p j, σ n (chart n c p j).val = (chart n c p (j + 1)).val)
    (L : ∀ n, C n → Type) [∀ n c, Field (L n c)] [∀ n c, Algebra K (L n c)]
    [∀ n c, FiniteDimensional K (L n c)]
    (points : ∀ n, ∀ c ∈ discMarked ρ eps (e n), P n c ≃ (L n c →ₐ[K] AlgebraicClosure K))
    (hN : ∀ n, ∀ c ∈ discMarked ρ eps (e n), e n c ≤ N n c)
    (V : ∀ n, C n → ℕ → Type) [∀ n c j, AddCommGroup (V n c j)]
    [∀ n c j, Module (L n c) (V n c j)] [∀ n c j, Module K (V n c j)]
    [∀ n c j, IsScalarTower K (L n c) (V n c j)]
    (res : ∀ n, ∀ c ∈ discMarked ρ eps (e n), ∀ j, j < e n c → V n c j ≃ₗ[L n c] L n c) :
    Tendsto (fun n => ((∑ c ∈ discMarked ρ eps (e n),
      ∑ j ∈ Finset.range (min (e n c) (N n c)), finrank K (V n c j) : ℕ) : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0) := by
  choose E hcenter step using fun n =>
    volume_center_cycle_glue (P n) (e n) (σ n) (center n) (chart n) (turn n)
  have allpow : ∀ k : ℕ, ρ ^ k ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
    intro k hk
    cases k with
    | zero => exact False.elim (hk (pow_zero ρ))
    | succ k => exact null _ (Nat.succ_pos k) hk
  have limit := (volume_grouped_cycle_mass (J := Unit) (D := D) (C := fun n _ => C n)
    (fun _ => ρ) (fun _ => eps) (fun _ => pos) (fun n _ => σ n) (fun _ => allpow)
    (fun n _ => e n) (fun n _ c => Fintype.card (P n c)) (fun n _ => P n)
    (fun _ _ _ => rfl) (fun n _ => E n) (fun n _ => step n)).2.1 ()
  refine limit.congr' (Eventually.of_forall fun n => ?_)
  apply congrArg (fun a : ℕ => (a : ℝ) / Fintype.card (D n))
  have mass := volume_marked_residue_mass (K := K) (discMarked ρ eps (e n))
    (P n) (e n) (N n) (center n) (chart n) (L n) (points n) (hN n) (V n) (res n)
  refine Eq.trans ?_ mass.2
  refine Finset.sum_congr rfl ?_
  intro c _
  symm
  calc
    _ = ∑ _p : P n c, e n c := by
      refine Finset.sum_congr rfl ?_
      intro p _
      exact (Fintype.card_congr (chart n c p).symm).trans (Fintype.card_fin _)
    _ = _ := by simp [Nat.mul_comm]

end Q473Plus.Cad