import Q473VolumeSheetRealizedLiminf
open Filter Topology AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4000000

open scoped Classical
open Fin.CommRing in
theorem volume_grouped_sheet_realized_liminf {ι I : Type} [Fintype ι]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P]
    (ρ : ι → P) (eps : ι → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, ι → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {Comp : ℕ → ι → Type} [∀ n i, Fintype (Comp n i)]
    (e deg : ∀ n i, Comp n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (O : ∀ n i, Comp n i → Type) [∀ n i c, Fintype (O n i c)]
    (count : ∀ n i c, Fintype.card (O n i c) = deg n i c)
    (cycles : ∀ n i, (Σ c, O n i c × Fin (e n i c)) ≃ D n)
    (advance : ∀ n i c a j, σ n i (cycles n i ⟨c,a,j⟩) = cycles n i ⟨c,a,j+1⟩)
    (r q : ℕ) (hq : 0 < q)
    (Y : ℕ → ∀ j, Resolution I j)
    [∀ n k, FiniteDimensional ℂ (Y n (q * k)).regular]
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {J : ℕ → Type} [∀ n, Finite (J n)]
    (W : ∀ n, J n → (Z n).Opens) [∀ n j, Nonempty (W n j)]
    [∀ n j, Algebra ℂ Γ(Z n, W n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (W n j)
      (algebraMap ℂ Γ(Z n, W n j) z) = algebraMap ℂ (Z n).functionField z)
    (w : ∀ n, ℕ → J n → (Z n).functionFieldˣ) (x : ∀ n, ι → ∀ j, Γ(Z n, W n j))
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (chart : ∀ n k j, A n k →ₗ[ℂ] Γ(Z n, W n j))
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (W n) (w n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hg : ∀ n k, Function.Injective (generic n k))
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (W n) (hZ n) (w n k) (q * k) (x n))
      →ₗ[ℂ] (Y n (q * k)).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n v i, x n v i ≠ 0)
    [∀ n v i, IsNoetherianRing (Fibre (x n v) i)]
    (B : ∀ n k v, BoundaryAtlas (chart n k) (x n v) (q * k))
    [∀ n k v, FiniteDimensional ℂ (B n k v).sections]
     (boundary : ι → Polynomial ℝ) (intersection : ι → ℝ)
    (bd : ∀ i, (boundary i).natDegree ≤ r)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ℕ → ι → Polynomial ℝ)
    (small : ∀ j i, (error j i).degree < (r : WithBot ℕ))
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) =
      ((∑ y ∈ discMarked (ρ i) (eps i) (e n i), e n i y * deg n i y : ℕ) : ℝ) * (boundary i).eval ((q * k : ℕ) : ℝ) + (error n i).eval ((q * k : ℕ) : ℝ))
    (C : ℕ → ℝ) (base : ℕ → ℕ)
    (err : ∀ n, ∀ᶠ k in atTop,
      |(finrank ℂ (A n k) : ℝ) - (Fintype.card (D n) : ℝ) * base (q * k)| ≤
      (Fintype.card (D n) : ℝ) * (C n * ((q * k : ℕ) : ℝ)^r))
    {c : ℝ} (hc : 0 < c)
    (baseBound : ∃ M : ℝ, ∀ᶠ k in atTop, (base (q * k) : ℝ) /
      ((q * k : ℕ) : ℝ)^(r+1) ≤ M)
    (baseValue : c = sInf {t : ℝ | ∀ᶠ k in atTop, (base (q * k) : ℝ) /
      ((q * k : ℕ) : ℝ)^(r+1) ≤ t})
    (T : ℕ → ℕ → Type) [∀ n k, AddCommGroup (T n k)] [∀ n k, Module ℂ (T n k)]
    [∀ n k, FiniteDimensional ℂ (T n k)]
    (embed : ∀ n, ∀ᶠ k in atTop, ∃ f : ↥(Y n (q * k)).regular →ₗ[ℂ] T n k,
      Function.Injective f)
    (p : ℕ → Polynomial ℝ) (degree : ∀ n, (p n).natDegree ≤ r + 1)
    (value : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (T n k) : ℝ) =
      (p n).eval ((q * k : ℕ) : ℝ)) :
    0 < ((r+1).factorial : ℝ) * c / 2 ∧
      ENNReal.ofReal (((r+1).factorial : ℝ) * c / 2) ≤
      liminf (fun n => limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop) atTop := by
  let reindex := fun n i c =>
    (Equiv.prodComm (Fin (e n i c)) (Fin (deg n i c))).trans
      (Equiv.prodCongr (Fintype.equivFinOfCardEq (count n i c)).symm (Equiv.refl _))
  let E : ∀ n i, (Σ c, Fin (e n i c) × Fin (deg n i c)) ≃ D n :=
    fun n i => (Equiv.sigmaCongrRight (reindex n i)).trans (cycles n i)
  have step : ∀ n i c j k, σ n i (E n i ⟨c,j,k⟩) = E n i ⟨c,j+1,k⟩ := by
    intro n i c j k
    exact advance n i c ((Fintype.equivFinOfCardEq (count n i c)).symm k) j
  exact volume_sheet_realized_liminf (Comp := Comp) ρ eps pos σ null e deg E step r q hq Y Z W hZ w x
    chart generic matching hg extension he hx B boundary intersection bd lead error small
    hilbert C base err hc baseBound baseValue T embed p degree value

end Q473Plus.Cad

