import Q473Plus.Volume.StageGeometry
open NormedSpace Set Filter LieAlgebra Topology Module
namespace Q473Plus.Volume
open Q473Plus.Cad
theorem StageGeometry.ofPeriod {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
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
    (data : ℕ → ∀ k, Restrictions ι (m k))
    {base : ℝ}  (hb : 0 < base)
    (hs : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ ((data n k).V 0)) atTop (𝓝 base))
    (ht : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (data n k).P) atTop (𝓝 (canonical n)))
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
    (leading : ι → ℝ)
    (hilbert : ∀ n v, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
      p.coeff r = leading v * (↑(∑ c ∈ marked v n, e v n c * deg v n c : ℕ) : ℝ) ∧
      ∀ᶠ k in atTop, (finrank ℂ ((data n k).W v) : ℝ) = p.eval (m k : ℝ)) : StageGeometry (p := p) T b ρ D f canonical
    := by
  choose lift hl using sur
  refine .ofFiber (fun i => z (loop i)) (fun i j => σ j (loop i))
    (fun i => γ (lift (loop i))) (fun i => act (lift (loop i))) identify
    (MonoidHom.id _) (fun i => ha _) ?_ Function.injective_id ?_
    hm hmpos data hb hs ht lengthWeight hw marked sheets e deg hdis hcard ?_ hmark leading hilbert
  · intro i j y
    simpa only [hl] using descent j (lift (loop i)) y
  · intro i x
    simpa only [hl,MonoidHom.id_apply] using compat (lift (loop i)) x
  · intro v n c hc x hx
    rw [← map_pow]
    exact hcycle v n c hc x hx
end Q473Plus.Volume
