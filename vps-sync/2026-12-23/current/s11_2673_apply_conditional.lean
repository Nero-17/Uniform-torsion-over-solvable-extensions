import Mathlib

namespace Q473.CE74.FixedSheets2673

/-- Tangents of u and δu⁻¹δ⁻¹ add at the identity.  The generated
ideal is taken over the rationals before extension to the local Lie algebra. -/
theorem fixed_zero {V M F C I : Type} [AddCommGroup V] [AddCommGroup M]
    [AddCommGroup F] (limit : ℝ) (nonneg : 0 ≤ limit)
    (openConj : C → Prop) (positive : 0 < limit → ∃ c, openConj c)
    (n : Set V) (localAd transport : C → V →+ V)
    (stable : ∀ c v, v ∈ n → transport c v ∈ n)
    (tangent : C → V → V)
    (productRule : ∀ c v, tangent c v = v + localAd c (-v))
    (normalLie : C → Set V)
    (commCurve : ∀ c, openConj c → ∀ v, tangent c v ∈ normalLie c)
    (maximal : ∀ c, openConj c → normalLie c ⊆ n)
    (embed : M →+ V) (ad : M →+ M)
    (conjugacy : ∀ c x, ∃ v, transport c (v - localAd c v) = embed (x - ad x))
    (ideal : Set M → Set M) (contains : ∀ s, s ⊆ ideal s)
    (extend : ∀ s, (∀ x ∈ s, embed x ∈ n) → ∀ x ∈ ideal s, embed x ∈ n)
    (proj : I → M →+ F)
    (retained : ∀ s i x, x ∈ ideal s → proj i x ≠ 0 →
      ∃ y ∈ ideal s, embed y ∉ n)
    (moves : ∃ i x, proj i x ≠ proj i (ad x)) : limit = 0 := by
  apply le_antisymm _ nonneg
  by_contra! h
  obtain ⟨c, hc⟩ := positive h
  have diff : ∀ v, v - localAd c v ∈ n := by
    intro v
    have hv := maximal c hc (commCurve c hc v)
    simpa only [productRule, map_neg, sub_eq_add_neg] using hv
  let s := Set.range (fun x => x - ad x)
  have inside : ∀ z ∈ s, embed z ∈ n := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := conjugacy c x
    rw [← hv]
    exact stable c _ (diff v)
  obtain ⟨i, x, hx⟩ := moves
  have mem : x - ad x ∈ s := ⟨x, rfl⟩
  have nz : proj i (x - ad x) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hx
  obtain ⟨y, hy, outside⟩ := retained s i _ (contains s mem) nz
  exact outside (extend s inside y hy)

end Q473.CE74.FixedSheets2673
