import TowerTargets18

open NormedSpace MeasureTheory Filter Set Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open UniformBombieriLang.BirationalTypes
open scoped Classical
namespace Q473Plus.Cad

/-- At one fixed level choose a subsequence separately for its canonical
limsup. The restriction map has the actual regular space as domain. -/
inductive RegularSectionCharts {ι : Type} (r : ℕ) (m : ℕ → ℕ)
    (X : ∀ k, Resolution ι (m k)) (W : Type) [Field W] [Algebra ℂ W]
    (vol : ℝ) : Prop where
  | charts {B : ℕ → Type} [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
      [∀ k, FiniteDimensional ℂ (B k)] (res : ∀ k, (X k).regular →ₗ[ℂ] B k)
      (localData : ∀ k, RestrictionCharts ℂ W (res k))
      (C : ℝ) (cost : ∀ᶠ k in atTop, (finrank ℂ (B k) : ℝ) ≤ C * (m k : ℝ)^r)
      (φ : ℕ → ℕ) (mono : StrictMono φ)
      (top : Tendsto (fun k => ((r+1).factorial : ℝ) / (m (φ k) : ℝ)^(r+1) *
        finrank ℂ (X (φ k)).regular) atTop (𝓝 vol)) :
      RegularSectionCharts r m X W vol

theorem RegularSectionCharts.growth {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    {X : ∀ k, Resolution ι (m k)} {W : Type} [Field W] [Algebra ℂ W] {vol : ℝ}
    (h : RegularSectionCharts r m X W vol)
    (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop) (hp : ∀ k, 0 < m k) :
    PluricanonicalGrowth ℂ W vol := by
  cases h with
  | charts res localData C cost φ mono top =>
    exact PluricanonicalGrowth.restriction (m := fun k => m (φ k)) (r := r)
      (c := ((r+1).factorial : ℝ)) (C := C)
      (fun k => res (φ k)) (by positivity) (hm.comp mono.tendsto_atTop)
      (fun k => hp (φ k)) top (mono.tendsto_atTop.eventually cost)
      (fun k => localData (φ k))

open Fin.CommRing in
theorem disc_input_of_charts {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (index : ℕ → ℕ) (fixed : ℕ → IntermediateField ℂ Ω → Prop)
    {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* G) (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hc : ∀ j, IsClosed (T j : Set G)) (anti : Antitone T)
    (σ : ∀ j, V →* Equiv.Perm (G ⧸ T j))
    (same : ∀ j a n, fixedSheets (σ j (π a)) n =
        fixedSheets (MulAction.toPermHom G (G ⧸ T j) (γ a)) n)
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    [SecondCountableTopology ℚ_[p]] [CompactSpace G] [MeasurableMul₂ G]
    [ZeroDimensionalSpace G] [Measure.IsMulLeftInvariant μ]
    {A L : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]
    [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (R : G →* Aˣ) (he : IsEmbedding (fun g => (R g : A)))
    (H : Subgroup G) (closed : IsClosed (H : Set G))
    (heq : (⋂ j, (T j : Set G)) = (H : Set G))
    (hst : ∀ g : G, ∀ Y ∈ tangentCore ℚ_[p] R H, adjointMatrix R g Y ∈ tangentCore ℚ_[p] R H)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (htop : ∀ x, groupTangent ℚ_[p] R ⊤ (f x))
    (D₀ : LieIdeal ℚ L) (hd : ∀ x, x ∈ D₀ ↔ f x ∈ tangentCore ℚ_[p] R H)
    (action : U → L → L) (act : ∀ a x, f (action a x) = adjointMatrix R (γ a) (f x))
    (ρ : V →* Equiv.Perm (retainedSum D₀))
    (compat : ∀ a x, (ρ (π a) x).val = action a x.val)
    (ν : Measure ℚ_[p]) [NullSingletonClass ν] [SigmaFinite ν]
    [∀ n : ℕ, Measure.IsAddLeftInvariant (Measure.pi (fun _ : Fin n => ν))]
    [∀ n : ℕ, Measure.IsOpenPosMeasure (Measure.pi (fun _ : Fin n => ν))]
    {ι : Type} [Fintype ι] (loop : ι → V)
    (w : ι → ℝ) (hw : ∀ v, 0 < w v) {C : ι → ℕ → Type}
    [∀ v n, Fintype (C v n)]
    (e deg : ∀ v n, C v n → ℕ) [∀ v n c, NeZero (e v n c)]
    (E : ∀ v n, (Σ c, Fin (e v n c) × Fin (deg v n c)) ≃ (G ⧸ T n))
    (step : ∀ v n c i j, σ n (loop v) (E v n ⟨c, i, j⟩) = E v n ⟨c, i+1, j⟩)
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hp : ∀ k, 0 < m k)
    (X : ℕ → ∀ k, Resolution ι (m k))
    (intersection : ι → ℝ)
    (D : ∀ n v, BoundaryHilbertData r (discMarked (ρ (loop v)) (w v) (e v n))
      (e v n) (deg v n) (intersection v) m (fun k => finrank ℂ ((X n k).B v).sections))
    {K : Type} [Field K] [Algebra ℂ K]
    (sections : ℕ → Submodule ℂ K) [∀ k, FiniteDimensional ℂ (sections k)]
    (Y : ∀ n, FiniteModel K sections (fun k => (m k : ℝ)) r (Fintype.card (G ⧸ T n)))
    (identify : ∀ n k, (X n k).A ≃ₗ[ℂ] (Y n).pull k)
    {base : ℝ} (hb : 0 < base)
    (hs : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1) *
      finrank ℂ (sections k)) atTop (𝓝 base))
    (volume : ℕ → ℝ)
    (upper : ∀ n, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
      (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1) * finrank ℂ (X n k).regular ≤ t)
    (stage : ℕ) (hstage : 0 < stage)
    (hiStage : ∀ᶠ n in atTop, index n = Fintype.card (G ⧸ T n) * stage)
    (charts : ∀ᶠ n in atTop, ∃ W : IntermediateField ℂ Ω,
      W.FG ∧ W ≠ ⊥ ∧ RegularSectionCharts r m (X n) W (volume n) ∧ fixed n W) :
    DiscTowerInput p index (fun n v => ∃ W : IntermediateField ℂ Ω,
      W.FG ∧ W ≠ ⊥ ∧ PluricanonicalGrowth ℂ W v ∧ fixed n W) := by
  refine DiscTowerInput.stageData π sur γ μ hi T hc anti σ same hr R he H closed heq hst
    f hbr htop D₀ hd action act ρ compat ν loop w hw e deg E step hm hp X intersection D
    sections Y identify hb hs volume upper stage hstage hiStage ?_
  filter_upwards [charts] with n hn
  obtain ⟨W, fg, ne, data, fix⟩ := hn
  exact ⟨W, fg, ne, data.growth hm hp, fix⟩

end Q473Plus.Cad
