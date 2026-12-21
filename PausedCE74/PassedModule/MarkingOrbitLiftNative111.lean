import MarkingOrbitRelNative111
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


noncomputable def orbitMoments111 [Fintype (V ≃ₗ[ZMod 3] W)]
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    : Quotient (markingOrbit111 V W Ω) →
      (momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V) → Ω) :=
  Quotient.lift (fun z : MarkingPair104 V W Ω => finiteMoments94 a z.1 z.2) (by
    intro z y h
    obtain ⟨u,hu⟩ := h
    exact (diagonal_fiber104 a shift z y).mpr
      ⟨u,hu,fun t ht => (diagonal_laws104 z t u).2.2 (ht.trans hu.symm)⟩)

theorem orbit_moments_injective111 [Fintype (V ≃ₗ[ZMod 3] W)]
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    : Function.Injective (orbitMoments111 a shift) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro z t h
  exact Quotient.sound ((diagonal_fiber104 a shift z t).mp h).exists

#print axioms orbit_moments_injective111
end Q473Plus.Lie.Grid.Model
