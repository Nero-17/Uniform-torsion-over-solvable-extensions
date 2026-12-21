import Q473VolumeTaggedAtlasRetained
import Q473VolumeCycleCenterDisc
import Q473Plus.Volume.AtlasCost
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4800000
theorem volume_chart_regular_liminf {J : Type} [Fintype J]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {I : ℕ → Type} [∀ n, Finite (I n)]
    (U : ∀ n, I n → (Z n).Opens) [∀ n j, Nonempty (U n j)]
    [∀ n j, Algebra ℂ Γ(Z n, U n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (U n j)
      (algebraMap ℂ Γ(Z n, U n j) z) = algebraMap ℂ (Z n).functionField z)
    (w : ∀ n, ℕ → I n → (Z n).functionFieldˣ)
    (x : ∀ n, J → ∀ j, Γ(Z n, U n j))
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (chart : ∀ n k j, A n k →ₗ[ℂ] Γ(Z n, U n j))
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (U n) (w n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (r : ℕ) (q : J → Polynomial ℝ) (bd : ∀ i, (q i).natDegree ≤ r)
    (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
    (hd : ∀ n, 0 < d n)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)] [∀ n i, DecidableEq (C n i)] (labels : ∀ n i, Finset (C n i))
    (tag : ∀ n i, I n → Option (C n i))
    (e deg : ∀ n i, C n i → ℕ)
    {P : ∀ n i, C n i → Type} [∀ n i c, Fintype (P n i c)]
    (center : ∀ n i, S n i → Σ c, P n i c)
    (disc : ∀ n i c (p : P n i c), Fin (e n i c) ≃ {s // center n i s = ⟨c,p⟩})
    (count : ∀ n i c, Fintype.card (P n i c) = deg n i c)
    (same : ∀ n i s, marked n i s ↔ (center n i s).1 ∈ labels n i)
    (outside : ∀ n i k (a : (B n k i).sections) j,
      (¬∃ y : ↥(labels n i), tag n i j = some y.val) → a.val j = 0)
    (err : ∀ n i, ↥(labels n i) → ℕ → Polynomial ℝ)
    (branch : ∀ n i (y : ↥(labels n i)),
      (∑ j ∈ Finset.range (e n i y.val), err n i y j).degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop,
        (finrank ℂ (LinearMap.range (volumeBranchRestriction (B n k i).sections
          (tag n i) y.val)) : ℝ) ≤
          (e n i y.val : ℝ) * deg n i y.val * (q i).eval (m k : ℝ) +
            (∑ j ∈ Finset.range (e n i y.val), err n i y j).eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      2 * c - ε < ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (A n (ψ k)) / d n) :
    let res := fun n k => LinearMap.pi fun i : J => LinearMap.pi fun j : I n =>
      ((Ideal.span ({x n i j ^ m k} : Set Γ(Z n, U n j))).restrictScalars ℂ).mkQ.comp (chart n k j)
    ∀ {D : Type} (Y : ℕ → ∀ j, Resolution D j)
      [∀ n k, FiniteDimensional ℂ (Y n (m k)).regular]
      (faithful : ∀ n k, Function.Injective (generic n k))
      (pull : ∀ n k, LinearMap.ker (res n k) →ₗ[ℂ] (Y n (m k)).M)
      (regular : ∀ n k a, pull n k a ∈ (Y n (m k)).regular)
      (read : ∀ n k, (Y n (m k)).M → (Z n).functionField)
      (unit : ∀ n, ℕ → (Z n).functionFieldˣ),
      (∀ n k a, read n k (pull n k a) = (unit n k : (Z n).functionField) * generic n k a.val) →
      ENNReal.ofReal (c / 2) ≤ liminf (fun n : ℕ =>
        limsup (fun j : ℕ => ENNReal.ofReal
          (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
            finrank ℂ (Y n j).regular / d n)) atTop) atTop := by
  classical
  intro res D Y hfin faithful pull regular read unit compat
  let embed : ∀ n k, LinearMap.ker (res n k) →ₗ[ℂ] (Y n (m k)).regular :=
    fun n k => (pull n k).codRestrict (Y n (m k)).regular (regular n k)
  have hinj : ∀ n k, Function.Injective (embed n k) := by
    intro n k a b h
    have he : pull n k a = pull n k b :=
      congrArg (fun z : (Y n (m k)).regular => z.val) h
    have hr := congrArg (read n k) he
    rw [compat, compat] at hr
    exact Subtype.ext (faithful n k (mul_left_cancel₀ (unit n k).ne_zero hr))
  have centers : ∀ n i, ↥(Finset.univ.filter (marked n i)) ≃
      (Σ y : ↥(labels n i), Fin (e n i y.val) × Fin (deg n i y.val)) := by
    intro n i
    apply Fintype.equivOfCardEq
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    let E : (Σ q : Σ c, P n i c, Fin (e n i q.1)) ≃ S n i :=
      (Equiv.sigmaCongrRight (fun q : Σ c, P n i c => disc n i q.1 q.2)).trans
        (Equiv.sigmaFiberEquiv (center n i))
    exact volume_cycle_center_attached (e := e n i) (center n i) E
      (fun q j => (disc n i q.1 q.2 j).property) (labels n i) (marked n i)
      (same n i) (deg n i) (count n i)
  have tail := volume_tagged_atlas_retained hm Z U hZ w x chart generic matching hx B r q bd
    intersection lead marked d id ψ tendsto_id hψ hd mass labels tag e deg centers
    outside err branch hc peak
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [tail] with n hn
  apply le_sInf
  intro b hb
  change ∀ᶠ j : ℕ in atTop, ENNReal.ofReal
    (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
      finrank ℂ (Y n j).regular / d n) ≤ b at hb
  obtain ⟨k, hk, hb'⟩ := (hn.and ((hm.comp hψ).eventually hb)).exists
  have hdim := LinearMap.finrank_le_finrank_of_injective _ (hinj n (ψ k))
  have hdim' : (finrank ℂ (LinearMap.ker (res n (ψ k))) : ℝ) ≤
      (finrank ℂ (Y n (m (ψ k))).regular : ℝ) := by exact_mod_cast hdim
  refine le_trans (ENNReal.ofReal_le_ofReal (le_trans hk.le ?_)) hb'
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdim' (by positivity)) (by positivity)
end Q473Plus.Cad

