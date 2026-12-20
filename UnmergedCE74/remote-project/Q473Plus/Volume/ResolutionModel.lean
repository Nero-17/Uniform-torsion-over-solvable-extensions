import Q473Plus.Volume.ResolutionStage
import Q473Plus.Volume.GeometricTower
import Q473Plus.Volume.PluricanonicalGrowth
open NormedSpace Set Filter LieAlgebra Topology Module
namespace Q473Plus.Volume
open Q473Plus.Cad Q473Plus.Volume.Cartier

inductive SectionRestriction (k K : Type) [Field k] [Field K] [Algebra k K]
    (r : ℕ) (m d : ℕ → ℕ) : Prop where
  | charts {P H : ℕ → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, FiniteDimensional k (P i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] [∀ i, FiniteDimensional k (H i)]
    (f : ∀ i, P i →ₗ[k] H i) {C : ℝ}
    (dim : ∀ i, finrank k (P i) = d i)
    (bound : ∀ᶠ i in atTop, (finrank k (H i) : ℝ) ≤ C * (m i : ℝ)^r)
    (reg : ∀ i, RestrictionCharts k K (f i)) : SectionRestriction k K r m d

theorem SectionRestriction.growth {k K : Type} [Field k] [Field K] [Algebra k K]
    {r : ℕ} {m d : ℕ → ℕ} {v : ℝ} {a : ℕ} (ha : 0 < a)
    (hm : Tendsto (fun i => (m i : ℝ)) atTop atTop) (hp : ∀ i, 0 < m i)
    (ht : Tendsto (fun i => (Nat.factorial (r+1) : ℝ) /
      (a * (m i : ℝ) ^ (r+1)) * d i) atTop (𝓝 v))
    (h : SectionRestriction k K r m d) : PluricanonicalGrowth k K v := by
  cases h with
  | charts f dim bound reg =>
    refine .restriction f (c := (Nat.factorial (r+1) : ℝ) / a) (by positivity)
      hm hp ?_ bound reg
    apply ht.congr'
    filter_upwards with i
    simp only [dim, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

inductive ResolutionModel {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedRing A] [NormedAlgebra ℚ_[p] A] [Algebra ℚ A]
    [IsScalarTower ℚ ℚ_[p] A] [LieRing L] [LieAlgebra ℚ L]
    (T : ℕ → Subgroup G) (b : ℕ) (ρ : G →* Aˣ) (D : LieIdeal ℚ L)
    (f : L →ₗ[ℚ] A) (canonical : ℕ → ℝ)

    : (ℕ → ℝ → Prop) → Prop where
  | period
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
      (intersection v) m (fun k => finrank ℂ ((X n k).B v).sections))
    {k E : Type} [Field k] [Field E] [Algebra k E]
    (target : ℕ → IntermediateField k E → Prop)
    (restriction : ∀ᶠ n in atTop, ∃ W : IntermediateField k E, W.FG ∧ W ≠ ⊥ ∧
      SectionRestriction k W r m (fun i => finrank ℂ (X n i).regular) ∧ target (b+n) W) :
    ResolutionModel (p := p) T b ρ D f canonical (fun j v => ∃ W : IntermediateField k E,
      W.FG ∧ W ≠ ⊥ ∧ PluricanonicalGrowth k W v ∧ target j W)

theorem ResolutionModel.stage {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedRing A] [NormedAlgebra ℚ_[p] A] [Algebra ℚ A]
    [IsScalarTower ℚ ℚ_[p] A] [LieRing L] [LieAlgebra ℚ L]
    (T : ℕ → Subgroup G) (b : ℕ) (ρ : G →* Aˣ) (D : LieIdeal ℚ L)
    (f : L →ₗ[ℚ] A) (canonical : ℕ → ℝ)

    {P : ℕ → ℝ → Prop} (h : ResolutionModel (p := p) T b ρ D f canonical P) :
    StageGeometry (p := p) T b ρ D f canonical ∧
      ∀ᶠ j in atTop, P (b+j) (canonical j) := by
  cases h with
  | period π sur γ act ha z compat loop identify σ descent hm hmpos X sections F N Y iso
      hg source hs ht weight hw marked sheets e deg dis card cyc mark intersection boundary
      target restriction =>
    refine ⟨StageGeometry.ofResolution T b ρ D f canonical π sur γ act ha z compat loop
      identify σ descent hm hmpos X sections F N Y iso hg source hs ht weight hw
      marked sheets e deg dis card cyc mark intersection boundary, ?_⟩
    filter_upwards [restriction] with n hn
    obtain ⟨W,fg,ne,rest,fixed⟩ := hn
    have pos : 0 < Fintype.card _ := Fintype.card_pos_iff.mpr
      ⟨(identify n).symm ((1 : T b) : T b ⧸ (T (b+n)).comap (T b).subtype)⟩
    exact ⟨W,fg,ne,rest.growth pos hm hmpos (ht n),fixed⟩

end Q473Plus.Volume

