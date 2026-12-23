import Mathlib

namespace Q473.CE74.Apply2407
open MeasureTheory

variable {G : Type*} [Group G] {H K : Subgroup G}

-- The canonical projection is specified by its values on representatives.
theorem projection_smul (p : G ⧸ H → G ⧸ K)
    (hp : ∀ a : G, p (a : G ⧸ H) = (a : G ⧸ K))
    (g : G) (x : G ⧸ H) : p (g • x) = g • p x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [hp a]
  exact hp (g * a)

-- Uniformity on a finite space means equality of all singleton masses.
theorem uniform_fibres [MeasurableSpace (G ⧸ H)]
    (μ : Measure (G ⧸ H)) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ H)), μ ((fun x => g • x) ⁻¹' A) = μ A)
    (p : G ⧸ H → G ⧸ K) (hp : ∀ a : G, p (a : G ⧸ H) = (a : G ⧸ K))
    (y z : G ⧸ K) : μ (p ⁻¹' {y}) = μ (p ⁻¹' {z}) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
  let g := b * a⁻¹
  have hg : g • (a : G ⧸ K) = (b : G ⧸ K) := by
    change ((b * a⁻¹ * a : G) : G ⧸ K) = (b : G ⧸ K)
    simp
  rw [← inv g (p ⁻¹' {(b : G ⧸ K)})]
  congr 1
  ext x
  change p x = (a : G ⧸ K) ↔ p (g • x) = (b : G ⧸ K)
  rw [projection_smul p hp, ← hg]
  exact (MulAction.injective g).eq_iff.symm

theorem fixed_tower (L : ℕ → Subgroup G) (hd : Antitone L)
    (hH : H = ⨅ n, L n) (p : ∀ n, G ⧸ H → G ⧸ L n)
    (hp : ∀ n (a : G), p n (a : G ⧸ H) = (a : G ⧸ L n)) (g : G) :
    Antitone (fun n => p n ⁻¹' {y | g • y = y}) ∧
    (⋂ n, p n ⁻¹' {y | g • y = y}) = {x | g • x = x} := by
  have test (n : ℕ) (a : G) :
      (a : G ⧸ H) ∈ p n ⁻¹' {y | g • y = y} ↔ (g * a)⁻¹ * a ∈ L n := by
    change g • p n (a : G ⧸ H) = p n (a : G ⧸ H) ↔ _
    rw [hp n a]
    change ((g * a : G) : G ⧸ L n) = (a : G ⧸ L n) ↔ _
    exact QuotientGroup.eq
  constructor
  · intro i j hij x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact (test i a).mpr (hd hij ((test j a).mp hx))
  · ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [Set.mem_iInter]
    refine (forall_congr' (fun n => test n a)).trans ?_
    change (∀ n, (g * a)⁻¹ * a ∈ L n) ↔ ((g * a : G) : G ⧸ H) = (a : G ⧸ H)
    rw [QuotientGroup.eq, hH, Subgroup.mem_iInf]

end Q473.CE74.Apply2407

namespace Q473.CE74.Apply2407
open MeasureTheory Filter Topology

variable {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y] [Nonempty Y]

theorem ratio (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → Y)
    (meas : ∀ y, MeasurableSet (p ⁻¹' {y}))
    (uniform : ∀ y z, μ (p ⁻¹' {y}) = μ (p ⁻¹' {z})) (s : Finset Y) :
    (μ (p ⁻¹' (↑s : Set Y))).toReal = (s.card : ℝ) / Fintype.card Y := by
  classical
  let y₀ : Y := Classical.arbitrary Y
  let A : Y → Set Ω := fun y => p ⁻¹' {y}
  have mass (t : Finset Y) :
      (μ (p ⁻¹' (↑t : Set Y))).toReal = (t.card : ℝ) * (μ (A y₀)).toReal := by
    have eq : p ⁻¹' (↑t : Set Y) = ⋃ y ∈ t, A y := by
      ext x
      simp [A]
    have dis : Set.PairwiseDisjoint (↑t : Set Y) A := by
      intro i _ j _ h
      exact Set.disjoint_left.mpr fun _ hi hj => h ((show _ = i from hi).symm.trans hj)
    rw [eq, measure_biUnion_finset dis (fun y _ => meas y),
      ENNReal.toReal_sum (fun y _ => measure_ne_top μ (A y))]
    calc
      _ = ∑ _y ∈ t, (μ (A y₀)).toReal := by
        apply Finset.sum_congr rfl
        intro y _
        exact congrArg ENNReal.toReal (uniform y y₀)
      _ = _ := by simp
  have total := mass Finset.univ
  simp only [Finset.coe_univ, Set.preimage_univ, measure_univ, ENNReal.toReal_one,
    Finset.card_univ] at total
  rw [mass, eq_div_iff (by positivity : (Fintype.card Y : ℝ) ≠ 0)]
  calc
    _ = (s.card : ℝ) * ((Fintype.card Y : ℝ) * (μ (A y₀)).toReal) := by ring
    _ = _ := by rw [← total, mul_one]

open scoped Classical in
theorem fixed_fraction {G : Type*} [Group G] {H : Subgroup G}
    [MeasurableSpace (G ⧸ H)] (μ : Measure (G ⧸ H)) [IsProbabilityMeasure μ]
    (inv : ∀ (g : G) (A : Set (G ⧸ H)), μ ((fun x => g • x) ⁻¹' A) = μ A)
    (L : ℕ → Subgroup G) (hd : Antitone L) (hH : H = ⨅ n, L n)
    [∀ n, Fintype (G ⧸ L n)]
    (p : ∀ n, G ⧸ H → G ⧸ L n)
    (hp : ∀ n (a : G), p n (a : G ⧸ H) = (a : G ⧸ L n))
    (meas : ∀ n y, MeasurableSet (p n ⁻¹' {y}))
    (g : G) (zero : μ {x | g • x = x} = 0) :
    Tendsto (fun n => (((Finset.univ : Finset (G ⧸ L n)).filter
      (fun y => g • y = y)).card : ℝ) / Fintype.card (G ⧸ L n)) atTop (𝓝 0) := by
  classical
  let E := fun n => p n ⁻¹' {y | g • y = y}
  let S := fun n => (Finset.univ : Finset (G ⧸ L n)).filter (fun y => g • y = y)
  have eq (n) : E n = p n ⁻¹' (↑(S n) : Set (G ⧸ L n)) := by
    ext x
    simp [E, S]
  have hm (n) : MeasurableSet (E n) := by
    have h : E n = ⋃ y ∈ S n, p n ⁻¹' {y} := by
      rw [eq]
      ext x
      simp
    rw [h]
    exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => meas n y
  have hr (n) : (μ (E n)).toReal = ((S n).card : ℝ) / Fintype.card (G ⧸ L n) := by
    rw [eq]
    exact ratio μ (p n) (meas n) (uniform_fibres μ inv (p n) (hp n)) (S n)
  obtain ⟨dec, inter⟩ := fixed_tower L hd hH p hp g
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hm n).nullMeasurableSet) dec ⟨0, measure_ne_top μ (E 0)⟩
  have hz : μ (⋂ n, E n) = 0 := by rw [show (⋂ n, E n) = _ from inter, zero]
  rw [hz] at h
  change Tendsto (fun n => ((S n).card : ℝ) / Fintype.card (G ⧸ L n)) atTop (𝓝 0)
  simpa only [Function.comp_def, hr, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

end Q473.CE74.Apply2407
