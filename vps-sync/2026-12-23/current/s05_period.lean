import Mathlib

namespace Q473.CE74.Period1312

/-- Deck translation on lifted loop endpoints. The covering inputs are
transitivity (project a path to a period) and trivial stabilizer at zero
(a closed lift contracts upstairs). -/
noncomputable def endpointEquiv {G L : Type*} [Group G] [AddCommGroup L]
    (lift : G → L → L)
    (one : ∀ x, lift 1 x = x)
    (concat : ∀ g h x, lift (g*h) x = lift g (lift h x))
    (deck : ∀ g x y, lift g (x+y) = lift g x + y)
    (path : ∀ v, ∃ g, lift g 0 = v)
    (contract : ∀ g, lift g 0 = 0 → g = 1) :
    G ≃* Multiplicative L := by
  let p : G →* Multiplicative L := {
    toFun := fun g => Multiplicative.ofAdd (lift g 0)
    map_one' := congrArg Multiplicative.ofAdd (one 0)
    map_mul' := by
      intro g h
      change Multiplicative.ofAdd (lift (g*h) 0) =
        Multiplicative.ofAdd (lift g 0 + lift h 0)
      rw [concat, ← deck, zero_add] }
  refine MulEquiv.ofBijective p ⟨?_, ?_⟩
  · intro g h eq
    apply mul_inv_eq_one.mp
    apply contract
    change (p (g*h⁻¹)).toAdd = 0
    rw [map_mul, map_inv, eq, mul_inv_cancel]
    rfl
  · intro x
    obtain ⟨g,hg⟩ := path x.toAdd
    exact ⟨g, congrArg Multiplicative.ofAdd hg⟩

/-- The integral restriction detects every complex linear lift, on exactly
the lattice carrying the period basis. -/
theorem integralFaithful {V L E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup L] [Module ℤ L] [Ring E] (m : ℕ)
    (basis : Module.Basis (Fin (2*m)) ℤ L)
    (period : L →+ V)
    (spans : Submodule.span ℂ (Set.range period) = ⊤)
    (lift : E →+* Module.End ℂ V) (detect : Function.Injective lift)
    (action : E →+* Module.End ℤ L)
    (compat : ∀ e v, lift e (period v) = period (action e v)) :
    Module.finrank ℤ L = 2*m ∧ Function.Injective action := by
  constructor
  · simpa using Module.finrank_eq_card_basis basis
  · intro e f h
    apply detect
    apply LinearMap.ext
    intro v
    have sub : Submodule.span ℂ (Set.range period) ≤
        LinearMap.ker (lift e - lift f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      change lift e (period w) - lift f (period w) = 0
      rw [compat, compat, h, sub_self]
    rw [spans] at sub
    have hv := LinearMap.mem_ker.mp (sub (show v ∈ (⊤ : Submodule ℂ V) from trivial))
    exact sub_eq_zero.mp hv

end Q473.CE74.Period1312
