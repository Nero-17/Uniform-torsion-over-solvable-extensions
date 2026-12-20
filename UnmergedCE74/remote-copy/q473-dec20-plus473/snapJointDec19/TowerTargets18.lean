import TowerPadic
import Q473Plus.Volume.TowerTargets
import Q473Plus.Cad.Level

open NormedSpace MeasureTheory Filter Set Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open UniformBombieriLang.BirationalTypes
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
inductive DiscTowerInput (p : ℕ) [Fact p.Prime] (index : ℕ → ℕ)
    (target : ℕ → ℝ → Prop) : Prop where
  | stageData {U V G : Type} [Group U] [Group V] [Group G]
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
    (models : ∀ᶠ n in atTop, target n (volume n)) :
    DiscTowerInput p index target

theorem DiscTowerInput.quantitative {p : ℕ} [Fact p.Prime] {index : ℕ → ℕ}
    {target : ℕ → ℝ → Prop} (h : DiscTowerInput p index target) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∃ v : ℝ, c * index n ≤ v ∧ target n v := by
  cases h with
  | stageData π sur γ μ hi T hc anti σ same hr R he H closed heq hst f hbr htop
      D₀ hd action act ρ compat ν loop w hw e deg E step hm hp X intersection D
      sections Y identify hb hs volume upper stage hstage hiStage models =>
    obtain ⟨positive, bound⟩ := padic_disc_volume π sur γ μ hi T hc anti σ same
      hr R he H closed heq hst f hbr htop D₀ hd action act ρ compat ν loop w hw
      e deg E step hm hp X intersection D sections Y identify hb hs volume upper
      index stage hstage hiStage
    refine ⟨_, positive, ?_⟩
    filter_upwards [bound, models] with n hn hx
    exact ⟨volume n, hn, hx⟩

variable {p : ℕ} [Fact p.Prime] {A G : Type} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {K : ℕ → Type} [∀ j, Group (K j)] [∀ j, Finite (K j)]

theorem disc_level_targets {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
    (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (π : ∀ j, G →* K j)
    (hm : Antitone fun j => (π j).ker)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hs : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (hp : ∀ i, 0 < i → ∀ j, IsPGroup p ((π j).comp (π i).ker.subtype).range)
    (σ : G →* (E ≃ₐ[k] E))
    (models : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      DiscTowerInput p (fun j => ((H.map (π j)).comap (π j)).index) (fun j vol =>
        ∃ W : IntermediateField k E, W.FG ∧ W ≠ ⊥ ∧
          PluricanonicalGrowth k W vol ∧
          (∀ g ∈ H, ∀ x ∈ W, σ g x = x) ∧
          (∀ g ∈ (π j).ker, ∀ x ∈ W, σ g x = x))) :
    ∃ C : ℕ, ∃ targets : Set (IntermediateField k E), targets.Finite ∧
      (∀ W ∈ targets, W ≠ ⊥ ∧ GeneralType k W) ∧
      ∀ J : Subgroup G, IsOpen (J : Set G) → C < J.index →
        ∃ W ∈ targets, ∀ g ∈ J, ∀ x ∈ W, σ g x = x := by
  apply level_intro hr ρ he π hm hf hs hp σ
  intro H closed infinite
  obtain ⟨c, hc, eventual⟩ := (models H closed infinite).quantitative
  obtain ⟨j, v, bound, W, fg, ne, sec, fixedH, fixedKer⟩ := eventual.exists
  have hj : 0 < ((H.map (π j)).comap (π j)).index := Subgroup.index_pos
  have pos : 0 < v := lt_of_lt_of_le (mul_pos hc (by exact_mod_cast hj)) bound
  have gt := (sec.toSections.sections pos).general ((IntermediateField.fg_top_iff).mpr
    (IntermediateField.essFiniteType_iff.mpr fg))
  refine ⟨j, W, ne, gt, ?_⟩
  rintro g ⟨y, hy, e⟩ x hx
  have mem : y⁻¹ * g ∈ (π j).ker := by
    change π j (y⁻¹ * g) = 1
    rw [map_mul, map_inv, e, inv_mul_cancel]
  calc
    σ g x = σ (y * (y⁻¹ * g)) x := by rw [mul_inv_cancel_left]
    _ = σ y (σ (y⁻¹ * g) x) := by rw [map_mul]; rfl
    _ = x := by rw [fixedKer _ mem _ hx, fixedH _ hy _ hx]

end Q473Plus.Cad
