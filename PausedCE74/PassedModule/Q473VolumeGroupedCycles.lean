import Q473VolumeActualGenericLength
import Q473VolumeDiscFactorial

open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_grouped_cycle_mass {J P : Type} [Group P]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (O : ∀ n i, C n i → Type) [∀ n i c, Fintype (O n i c)]
    (count : ∀ n i c, Fintype.card (O n i c) = deg n i c)
    (cycles : ∀ n i, (Σ c, O n i c × Fin (e n i c)) ≃ D n)
    (advance : ∀ n i c a j, σ n i (cycles n i ⟨c,a,j⟩) = cycles n i ⟨c,a,j+1⟩) :
    (∀ n i, (Finset.univ.filter (fun d : D n =>
      ((cycles n i).symm d).1 ∈ discMarked (ρ i) (eps i) (e n i))).card =
      ∑ c ∈ discMarked (ρ i) (eps i) (e n i), e n i c * deg n i c) ∧
    (∀ i, Tendsto (fun n =>
      ((∑ c ∈ discMarked (ρ i) (eps i) (e n i), e n i c * deg n i c : ℕ) : ℝ) /
        Fintype.card (D n)) atTop (𝓝 0)) ∧
    (∀ n i, Fintype.card (D n) = ∑ c, e n i c * deg n i c) := by
  let reindex := fun n i c =>
    (Equiv.prodComm (Fin (e n i c)) (Fin (deg n i c))).trans
      (Equiv.prodCongr (Fintype.equivFinOfCardEq (count n i c)).symm
        (Equiv.refl (Fin (e n i c))))
  let E : ∀ n i, (Σ c, Fin (e n i c) × Fin (deg n i c)) ≃ D n :=
    fun n i => (Equiv.sigmaCongrRight (reindex n i)).trans (cycles n i)
  have step : ∀ n i c j k, σ n i (E n i ⟨c,j,k⟩) = E n i ⟨c,j+1,k⟩ := by
    intro n i c j k
    exact advance n i c ((Fintype.equivFinOfCardEq (count n i c)).symm k) j
  have h := volume_actual_generic_length (C := C) ρ eps pos σ null e deg E step
  refine ⟨?_, ?_, h.2.2⟩
  · intro n i
    refine branch_sheet_mass (e n i) (deg n i) (E n i)
      (fun d => ((cycles n i).symm d).1) ?_ (discMarked (ρ i) (eps i) (e n i))
    intro c j k
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  · intro i
    refine (h.2.1 i).congr' (Eventually.of_forall fun n => ?_)
    exact congrArg (fun a : ℕ => (a : ℝ) / Fintype.card (D n)) (h.1 n i)

end Q473Plus.Cad
