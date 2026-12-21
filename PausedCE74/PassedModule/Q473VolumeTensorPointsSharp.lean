import Q473VolumeTensorPointsTail
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4000000

open scoped Classical
open Fin.CommRing in
theorem volume_tensor_points_sharp {ι I : Type} [Fintype ι]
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
    [∀ n, CommRing (M₀ n)] [∀ n, Algebra (R₀ n) (M₀ n)]
    [∀ n, AddCommGroup (F₀ n)] [∀ n, Module K₀ (F₀ n)] [∀ n, Fintype (I₀ n)]
    (frame : ∀ n, Module.Basis (I₀ n) (R₀ n) (M₀ n))
    (coverGen : ∀ n, TensorProduct (R₀ n) K₀ (M₀ n) ≃ₗ[K₀] F₀ n)
    [∀ n, Fintype (TensorProduct (R₀ n) ℂ (M₀ n) →ₐ[ℂ] ℂ)]
    [∀ n, IsReduced (TensorProduct (R₀ n) ℂ (M₀ n))]
    (points : ∀ n, D n ≃ (TensorProduct (R₀ n) ℂ (M₀ n) →ₐ[ℂ] ℂ))
    (intersection : ι → ℝ) (r : ℕ) 
    {m : ℕ → ℕ → ℕ} (hm : ∀ n, Tendsto (m n) atTop atTop)
    (Y : ℕ → ∀ j, Resolution I j) {cL : ℝ}
    (N : ℕ) (lower : ∀ n ≥ N, (finrank K₀ (F₀ n) : ℝ) * cL -
      (r + 1 : ℝ) * ∑ i, intersection i * ((∑ y ∈ discMarked (ρ i) (eps i) (e n i),
        e n i y * finrank (K i) (U n i y) : ℕ) : ℝ) ≤
      sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m n k : ℝ)^(r+1) *
          finrank ℂ (Y n (m n k)).regular ≤ t}) :
    ENNReal.ofReal cL ≤ liminf (fun l : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
      (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y l j).regular /
        (Fintype.card (D l) : ℝ))) atTop) atTop := by
  have degree (n : ℕ) : finrank K₀ (F₀ n) = Fintype.card (D n) :=
    volume_tensor_cover_degree (frame n) (coverGen n) (points n)
  have hlim : Tendsto ENNReal.ofReal (𝓝[<] cL) (𝓝 (ENNReal.ofReal cL)) :=
    ENNReal.continuous_ofReal.continuousWithinAt
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have h := volume_tensor_points_tail (Comp := Comp) (R := R) (K := K) (M := M) (U := U)
    (m := m) (R₀ := R₀) (M₀ := M₀) (F₀ := F₀) (K₀ := K₀) (I₀ := I₀)
    ρ eps pos σ null e fgen center localChart turn frame coverGen points intersection r
    (ψ := id) tendsto_id hm Y (show b < cL from hb) N lower
  simpa only [id_eq, degree] using h

#print axioms volume_tensor_points_sharp
end Q473Plus.Cad
