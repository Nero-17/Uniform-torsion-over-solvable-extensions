import Mathlib

namespace Q473.CE74.Fixed2407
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

end Q473.CE74.Fixed2407
