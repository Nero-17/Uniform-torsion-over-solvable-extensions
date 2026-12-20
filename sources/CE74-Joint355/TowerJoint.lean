import TowerBranches
import TowerSpaces

open MeasureTheory Filter Set Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem joint_disc_volume {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* G) (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hc : ∀ j, IsClosed (T j : Set G)) (anti : Antitone T)
    (σ : ∀ j, V →* Equiv.Perm (G ⧸ T j))
    (same : ∀ j a n, fixedSheets (σ j (π a)) n =
        fixedSheets (MulAction.toPermHom G (G ⧸ T j) (γ a)) n)
    {A ι : Type} [Group A] [Fintype ι] (ρ : V →* A) (loop : ι → V)
    (null : ∀ a : U, ρ (π a) ≠ 1 →
      μ (conjugacyEvent (γ a) (⋂ j, (T j : Set G))) = 0)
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
    (index : ℕ → ℕ) (stage : ℕ) (hstage : 0 < stage)
    (hiStage : ∀ᶠ n in atTop, index n = Fintype.card (G ⧸ T n) * stage) :
    0 < base / (2 * (stage : ℝ)) ∧
      ∀ᶠ j in atTop, base / (2 * (stage : ℝ)) * index j ≤ volume j := by
  let marked := fun v n => discMarked (ρ (loop v)) (w v) (e v n)
  let mass := fun n v => ∑ c ∈ marked v n, e v n c * deg v n c
  let leading := fun v => intersection v / (r.factorial : ℝ)
  let weight := fun v => (Nat.factorial (r+1) : ℝ) * leading v
  refine tower_fixed_proportion (degree := fun n => Fintype.card (G ⧸ T n))
    mass weight hb hstage (Eventually.of_forall fun n => Fintype.card_pos) hiStage ?_ ?_
  · intro v
    exact descended_disc_mass π sur γ μ hi T hc anti σ same ρ (loop v) null (hw v)
      (e v) (deg v) (E v) (step v)
  refine Eventually.of_forall fun n => ?_
  have hilb := tower_boundary_hilbert hm (fun n k => (X n k).data) marked e deg intersection D
  obtain ⟨coeff, poly⟩ := simultaneous_hilbert_formula (r := r)
    (fun k v => (finrank ℂ ((X n k).B v).sections : ℝ)) m
    (fun v => leading v * (mass n v : ℝ)) (hilb n)
  refine tower_resolution_loss hm (X n)
    (fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1))
    (fun k => by positivity) ?_ (upper n) weight (mass n)
    (fun v (j : Fin r) => (Nat.factorial (r+1) : ℝ) * coeff v j) ?_
  · have h := (Y n).volume hm (fun k => by exact_mod_cast hp k) hs
    apply h.congr'
    filter_upwards with k
    rw [(identify n k).finrank_eq]
  · filter_upwards [poly] with k hk
    intro v
    have h := normalize_hilbert (m := (m k : ℝ)) (d := 1)
      (by exact_mod_cast hp k) (by norm_num) (Nat.factorial (r+1) : ℝ)
      (leading v) (mass n v : ℝ) (coeff v) (hk v)
    simpa only [one_mul, div_one, weight] using h.le

end Q473Plus.Cad
