import Q473Plus.PeriodStage
import Q473Plus.Volume.DiscTower
open NormedSpace Set Filter LieAlgebra Topology Module
namespace Q473Plus.Volume
open Q473Plus.Cad
open Cartier
open scoped Classical
open Fin.CommRing in
theorem StageGeometry.ofResolvedDiscs {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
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
    {base : ℝ}  (hb : 0 < base)
    (hs : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (X n k).A) atTop (𝓝 base))
    (ht : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (X n k).regular) atTop (𝓝 (canonical n)))
    (lengthWeight : ι → ℝ) (hw : ∀ v, 0 < lengthWeight v)
    {C : ι → ℕ → Type}
    [∀ v n, Fintype (C v n)]
    (e deg : ∀ v n, C v n → ℕ) [∀ v n c, NeZero (e v n c)]
    (E : ∀ v n, (Σ c, Fin (e v n c) × Fin (deg v n c)) ≃ S n)
    (step : ∀ v n c i j, σ n (loop v) (E v n ⟨c, i, j⟩) = E v n ⟨c, i+1, j⟩)
    (intersection : ι → ℝ)
    (H : ∀ n v, BoundaryHilbertData r
      (discMarked (z (loop v)) (lengthWeight v) (e v n)) (e v n) (deg v n)
      (intersection v) m (fun k => finrank ℂ ((X n k).B v).sections)) :
    StageGeometry (p := p) T b ρ D f canonical := by
  let marked := fun v n => discMarked (z (loop v)) (lengthWeight v) (e v n)
  let data := fun n k => (X n k).data
  refine StageGeometry.ofPeriod T b ρ D f canonical π sur γ act ha z compat loop
    identify σ descent hm hmpos data hb ?_ ht lengthWeight hw marked
    (fun v n c => cycleSheets (discEmbedding (E v n) c)) e deg ?_ ?_ ?_ ?_
    (fun v => intersection v / (r.factorial : ℝ))
    (tower_boundary_hilbert hm data marked e deg intersection H)
  · intro n
    simpa only [data, Resolution.source_rank] using hs n
  · intro v n
    apply cycleSheets_disjoint
    intro c _ b _ hne i j he
    exact hne (congrArg Sigma.fst ((E v n).injective he))
  · intro v n c _
    exact cycleSheets_card _
  · intro v n c _ x hx
    rw [map_pow]
    exact cycleSheets_fixed _ _ (step v n c) x hx
  · intro v n c h
    exact (Finset.mem_filter.mp h).2

end Q473Plus.Volume
