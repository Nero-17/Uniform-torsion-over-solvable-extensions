import Q473Plus.PeriodStage
import Q473Plus.Volume.GlobalTower
open NormedSpace Set Filter LieAlgebra Topology Module
namespace Q473Plus.Volume
open Q473Plus.Cad Q473Plus.Volume.Cartier
theorem StageGeometry.ofResolution {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedRing A] [NormedAlgebra ℚ_[p] A] [Algebra ℚ A]
    [IsScalarTower ℚ ℚ_[p] A] [LieRing L] [LieAlgebra ℚ L]
    (T : ℕ → Subgroup G) (b : ℕ) (ρ : G →* Aˣ) (D : LieIdeal ℚ L)
    (f : L →ₗ[ℚ] A) (canonical : ℕ → ℝ)

    {U V : Type} [Group U] [Group V]
    (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* T b) (act : U → L ≃ₗ⁅ℚ⁆ L)
    (ha : ∀ a x, f (act a x) = adjointMatrix ρ (γ a).val (f x))
    (z : V →* Equiv.Perm (retainedSum D))
    (compat : ∀ a x, (z (π a) x).val = act a x.val)
    {ι : Type} [Fintype ι] {r : ℕ}
    (loop : ι → V)
    {S : ℕ → Type} [∀ n, Fintype (S n)]
    (identify : ∀ j, S j ≃ T b ⧸ (T (b+j)).comap (T b).subtype)
    (σ : ∀ j, V →* Equiv.Perm (S j))
    (descent : ∀ j a y, identify j (σ j (π a) y) = γ a • identify j y)
    {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hmpos : ∀ k, 0 < m k)
    (X : ℕ → ∀ k, Resolution ι (m k))
    {K : Type} [Field K] [Algebra ℂ K]
    (sections : ℕ → Submodule ℂ K) [∀ k, FiniteDimensional ℂ (sections k)]
    {δ : ℕ} (F : FiniteModel K sections (fun k => (m k : ℝ)) r δ)
    (N : ∀ k, FixedChart (m k) (F.pull k))
    (Y : ∀ n, FiniteModel K sections (fun k => (m k : ℝ)) r (Fintype.card (S n)))
    (iso : ∀ n k, (X n k).A ≃ₗ[ℂ] (Y n).pull k)
    {growth base : ℝ} (hg : 0 < growth)
    (source : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1) *
      finrank ℂ (N k).A) atTop (𝓝 growth))
    (hs : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k : ℝ) ^ (r+1) *
      finrank ℂ (sections k)) atTop (𝓝 base))
    (ht : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (X n k).regular) atTop (𝓝 (canonical n)))
    (lengthWeight : ι → ℝ) (hw : ∀ v, 0 < lengthWeight v)
    {C : ι → ℕ → Type}
    (marked : ∀ v n, Finset (C v n))
    (sheets : ∀ v n, C v n → Finset (S n))
    (e deg : ∀ v n, C v n → ℕ)
    (hdis : ∀ v n, (marked v n : Set (C v n)).PairwiseDisjoint (sheets v n))
    (hcard : ∀ v n c, c ∈ marked v n →
      (sheets v n c).card = e v n c * deg v n c)
    (hcycle : ∀ v n c, c ∈ marked v n →
      ∀ x ∈ sheets v n c, (σ n (loop v ^ e v n c)) x = x)
    (hmark : ∀ v n c, c ∈ marked v n →
      MarkedIndex (orderOf (z (loop v))) (lengthWeight v) (e v n c))
    (intersection : ι → ℝ)
    (boundary : ∀ n v, BoundaryHilbertData r (marked v n) (e v n) (deg v n)
      (intersection v) m (fun k => finrank ℂ ((X n k).B v).sections)) :
    StageGeometry (p := p) T b ρ D f canonical := by
  have hb := big_from_fixed_cover F N hm hmpos hg source hs
  let data := fun n k => (X n k).data
  refine StageGeometry.ofPeriod T b ρ D f canonical π sur γ act ha z compat loop
    identify σ descent hm hmpos data hb ?_ ht lengthWeight hw marked sheets e deg
    hdis hcard hcycle hmark (fun v => intersection v / (r.factorial : ℝ))
    (tower_boundary_hilbert hm data marked e deg intersection boundary)
  intro n
  haveI : Nonempty (S n) := ⟨(identify n).symm ((1 : T b) : T b ⧸ (T (b+n)).comap (T b).subtype)⟩
  have h := (Y n).volume hm (fun k => by exact_mod_cast hmpos k) hs
  have h' := normalized_finite_volume (a := fun k => (finrank ℂ ((Y n).pull k) : ℝ))
    (m := fun k => (m k : ℝ) ^ (r+1)) (factor := (Nat.factorial (r+1) : ℝ))
    (Fintype.card_pos (α := S n)) h
  apply h'.congr'
  filter_upwards with k
  simp only [data, Resolution.source_rank, (iso n k).finrank_eq]
end Q473Plus.Volume

