import Q473VolumeCoverTwistError
import Q473VolumeGroupedSheetPushHalf
import Q473VolumeCenterCycleGlue
import Q473VolumeTensorCenters
import Q473VolumeGeneralTypeGrowth
import Q473VolumeTensorSeparation
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4000000

open scoped Classical
open Fin.CommRing in
theorem volume_tensor_rank_loss {ι : Type} [Fintype ι]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P]
    (ρ : ι → P) (eps : ι → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, ι → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {Comp : ℕ → ι → Type} [∀ n i, Fintype (Comp n i)]
    (e : ∀ n i, Comp n i → ℕ) [∀ n i x, NeZero (e n i x)]
    {R : ℕ → ι → Type} {K : ι → Type} [∀ n i, CommRing (R n i)] [∀ i, Field (K i)]
    [∀ n i, Algebra (R n i) (K i)] [∀ n i, Algebra (R n i) ℂ]
    {M U : ∀ n i, Comp n i → Type}
    [∀ n i c, CommRing (M n i c)] [∀ n i c, Algebra (R n i) (M n i c)]
    [∀ n i c, AddCommGroup (U n i c)] [∀ n i c, Module (K i) (U n i c)]
    
    [∀ n i c, Fintype (TensorProduct (R n i) ℂ (M n i c) →ₐ[ℂ] ℂ)] [∀ n i c, Module.Finite (R n i) (M n i c)]
    [∀ n i c, Module.Free (R n i) (M n i c)]
    (fgen : ∀ n i c, TensorProduct (R n i) (K i) (M n i c) ≃ₗ[K i] U n i c)
    [∀ n i c, IsReduced (TensorProduct (R n i) ℂ (M n i c))]
    (center : ∀ n i, D n → Σ c, (TensorProduct (R n i) ℂ (M n i c) →ₐ[ℂ] ℂ))
    (localChart : ∀ n i c (a : TensorProduct (R n i) ℂ (M n i c) →ₐ[ℂ] ℂ),
      Fin (e n i c) ≃ {s // center n i s = ⟨c,a⟩})
    (turn : ∀ n i c a j, σ n i (localChart n i c a j).val =
      (localChart n i c a (j+1)).val)
    {R₀ M₀ F₀ I₀ : ℕ → Type} {K₀ : Type} [Field K₀]
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra (R₀ n) K₀] [∀ n, Algebra (R₀ n) ℂ]
    [∀ n, AddCommGroup (M₀ n)] [∀ n, Module (R₀ n) (M₀ n)]
    [∀ n, AddCommGroup (F₀ n)] [∀ n, Module K₀ (F₀ n)] [∀ n, Fintype (I₀ n)]
    (frame : ∀ n, Module.Basis (I₀ n) (R₀ n) (M₀ n))
    (coverGen : ∀ n, TensorProduct (R₀ n) K₀ (M₀ n) ≃ₗ[K₀] F₀ n)
    (coverPt : ∀ n, TensorProduct (R₀ n) ℂ (M₀ n) ≃ₗ[ℂ] (D n → ℂ))
    (intersection : ι → ℝ) (r : ℕ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    (∀ n, finrank K₀ (F₀ n) = Fintype.card (D n)) ∧
    Tendsto (fun j => ((r + 1 : ℝ) * ∑ i, intersection i *
      ((∑ y ∈ discMarked (ρ i) (eps i) (e (ψ j) i),
        e (ψ j) i y * finrank (K i) (U (ψ j) i y) : ℕ) : ℝ)) /
      (finrank K₀ (F₀ (ψ j)) : ℝ)) atTop (𝓝 0) := by
  have same : ∀ n, finrank K₀ (F₀ n) = Fintype.card (D n) :=
    fun n => volume_free_fibre_rank (frame n) (coverGen n) (coverPt n)
  refine ⟨same, ?_⟩
  let deg := fun n i c => finrank (K i) (U n i c)
  let basis := fun n i c => Module.Free.chooseBasis (R n i) (M n i c)
  letI : ∀ n i c, Fintype (Module.Free.ChooseBasisIndex (R n i) (M n i c)) :=
    fun n i c => Fintype.ofFinite _
  have separate := fun n i c => volume_tensor_separation (basis n i c)
  let O := fun n i c => (TensorProduct (R n i) ℂ (M n i c) →ₐ[ℂ] ℂ)
  have count : ∀ n i c, Fintype.card (O n i c) = finrank (K i) (U n i c) :=
    fun n i c => volume_tensor_center_count (basis n i c) (fgen n i c)
      (separate n i c)
  have glue := fun n i => volume_center_cycle_glue (O n i) (e n i) (σ n i)
    (center n i) (localChart n i) (turn n i)
  let cycles := fun n i => Classical.choose (glue n i)
  have advance := fun n i => (Classical.choose_spec (glue n i)).2
  let reindex := fun n i c =>
    (Equiv.prodComm (Fin (e n i c)) (Fin (deg n i c))).trans
      (Equiv.prodCongr (Fintype.equivFinOfCardEq (count n i c)).symm (Equiv.refl _))
  let E : ∀ n i, (Σ c, Fin (e n i c) × Fin (deg n i c)) ≃ D n :=
    fun n i => (Equiv.sigmaCongrRight (reindex n i)).trans (cycles n i)
  have step : ∀ n i c j k, σ n i (E n i ⟨c,j,k⟩) = E n i ⟨c,j+1,k⟩ := by
    intro n i c j k
    exact advance n i c ((Fintype.equivFinOfCardEq (count n i c)).symm k) j
  obtain ⟨eq, mass, _⟩ := volume_actual_generic_length ρ eps pos σ null e deg E step
  let rank := fun n i => ∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y
  have small (i : ι) : Tendsto (fun n => (rank n i : ℝ) / Fintype.card (D n))
      atTop (𝓝 0) := by
    apply (mass i).congr'
    exact Filter.Eventually.of_forall fun n =>
      congrArg (fun x : ℕ => (x : ℝ) / Fintype.card (D n)) (eq n i)
  have tend : Tendsto (fun n => ∑ i, intersection i * ((rank n i : ℝ) /
      Fintype.card (D n))) atTop (𝓝 (∑ i, intersection i * (0 : ℝ))) :=
    tendsto_finsetSum _ fun i _ => (small i).const_mul (intersection i)
  simp only [mul_zero, Finset.sum_const_zero] at tend
  have h := (tend.const_mul (r + 1 : ℝ)).comp hψ
  simp only [Function.comp_def, mul_zero] at h
  simpa only [same, mul_div_assoc, Finset.sum_div, rank, deg] using h

#print axioms volume_tensor_rank_loss
end Q473Plus.Cad

