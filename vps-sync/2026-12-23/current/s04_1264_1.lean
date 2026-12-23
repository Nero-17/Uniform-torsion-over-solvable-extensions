import Mathlib

namespace Q473.L1264

open Module

/-- T is the geometric N-torsion, K the fixed torsion field, P the
F-defined principal polarisations. The geometric normal form and
perfection are separate geometric inputs. No rationality of the
normalising automorphisms is required. -/
theorem same_torsion_field
    {N a : ℕ} [NeZero N] (ha : 0 < a)
    {Ω : Type*} [Field Ω] (K : Subfield Ω)
    {T : Type*} [AddCommGroup T] [Module (ZMod N) T]
    {P : Type*} (p₀ : P)
    (b : Basis (Fin a ⊕ Fin a) (ZMod N) T)
    (rational : T → Prop) (torsion : ∀ x, rational x)
    (ζ : Ω) (primitive : IsPrimitiveRoot ζ N)
    (e : P → T → T → Ω)
    (defined : ∀ p x y, rational x → rational y → e p x y ∈ K)
    (perfect : ∀ f : T →ₗ[ZMod N] ZMod N,
      ∃ y, ∀ x, ∀ m : ℕ, f x = (m : ZMod N) → e p₀ x y = ζ ^ m)
    (normal : ∀ p, ∃ u : T ≃ₗ[ZMod N] T,
      (∀ i j, e p (u (b (.inl i))) (u (b (.inl j))) = 1) ∧
      (∀ i j, e p (u (b (.inr i))) (u (b (.inr j))) = 1) ∧
      (∀ i j, e p (u (b (.inl i))) (u (b (.inr j))) =
        if i = j then ζ else 1)) :
    (∃ z : K, (z : Ω) = ζ ∧ IsPrimitiveRoot (z : Ω) N) ∧
    ∀ p, ∃ c : Basis (Fin a ⊕ Fin a) (ZMod N) T,
      (∀ i, rational (c i)) ∧
      (∀ i j, e p (c (.inl i)) (c (.inl j)) = 1) ∧
      (∀ i j, e p (c (.inr i)) (c (.inr j)) = 1) ∧
      (∀ i j, e p (c (.inl i)) (c (.inr j)) =
        if i = j then ζ else 1) := by
  classical
  constructor
  · have hz : ζ ∈ K := by
      let i : Fin a ⊕ Fin a := .inl ⟨0, ha⟩
      obtain ⟨y, hy⟩ := perfect (b.coord i)
      have hm := defined p₀ (b i) y (torsion _) (torsion _)
      rw [hy (b i) 1 (by simp), pow_one] at hm
      exact hm
    exact ⟨⟨ζ, hz⟩, rfl, primitive⟩
  · intro p
    obtain ⟨u, h₁, h₂, h₃⟩ := normal p
    refine ⟨b.map u, fun i => torsion _, ?_, ?_, ?_⟩
    · simpa only [Basis.map_apply] using h₁
    · simpa only [Basis.map_apply] using h₂
    · simpa only [Basis.map_apply] using h₃

end Q473.L1264
