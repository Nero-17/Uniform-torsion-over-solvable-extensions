import Mathlib

namespace Q473.CE74.BC2470

/-- The geometric vocabulary is indexed by the variety, divisor and open.
The derivative is a function of the variation, not a separate input. -/
structure Geometry where
  Variety : Type
  Point : Variety → Type
  Div : Variety → Type
  [divGroup : ∀ Y, AddCommGroup (Div Y)]
  smooth : Variety → Prop
  projective : Variety → Prop
  reduced : ∀ Y, Div Y → Prop
  snc : ∀ Y, Div Y → Prop
  support : ∀ Y, Div Y → Set (Point Y)
  canonical : ∀ Y, Div Y
  big : ∀ Y, Div Y → Prop
  VHS : ∀ Y, Set (Point Y) → Type
  polarized : ∀ Y U, VHS Y U → Prop
  integral : ∀ Y U, VHS Y U → Prop
  pure : ∀ Y U, VHS Y U → Prop
  tangent : ∀ Y, Point Y → Type
  [tg : ∀ Y y, AddCommGroup (tangent Y y)]
  [tm : ∀ Y y, Module ℂ (tangent Y y)]
  periodTangent : ∀ Y U, VHS Y U → Type
  [pg : ∀ Y U V, AddCommGroup (periodTangent Y U V)]
  [pm : ∀ Y U V, Module ℂ (periodTangent Y U V)]
  derivative : ∀ Y U (V : VHS Y U) (y : Point Y), y ∈ U →
    tangent Y y →ₗ[ℂ] periodTangent Y U V

attribute [local instance] Geometry.divGroup Geometry.tg Geometry.tm Geometry.pg Geometry.pm

variable (G : Geometry)

def BC11 : Prop :=
  ∀ (Y : G.Variety) (D : G.Div Y) (V : G.VHS Y (G.support Y D)ᶜ),
    G.smooth Y → G.projective Y → G.reduced Y D → G.snc Y D →
    G.polarized Y _ V → G.integral Y _ V → G.pure Y _ V →
    (∃ (y : G.Point Y) (hy : y ∈ (G.support Y D)ᶜ),
      Function.Injective (G.derivative Y _ V y hy)) →
    G.big Y (G.canonical Y + D)

theorem big_at_lift (bc : BC11 G) (Y : G.Variety) (D : G.Div Y)
    (V : G.VHS Y (G.support Y D)ᶜ)
    (hs : G.smooth Y) (hp : G.projective Y) (hr : G.reduced Y D)
    (hn : G.snc Y D) (hpol : G.polarized Y _ V) (hi : G.integral Y _ V)
    (hu : G.pure Y _ V) {T : Type} [AddCommGroup T] [Module ℂ T]
    (original : T →ₗ[ℂ] G.periodTangent Y _ V) (imm : Function.Injective original)
    (lift : ∃ (y : G.Point Y) (hy : y ∈ (G.support Y D)ᶜ)
      (df : G.tangent Y y ≃ₗ[ℂ] T),
      G.derivative Y _ V y hy = original.comp df.toLinearMap) :
    G.big Y (G.canonical Y + D) := by
  obtain ⟨y, hy, df, chain⟩ := lift
  refine bc Y D V hs hp hr hn hpol hi hu ⟨y, hy, ?_⟩
  rw [chain]
  exact imm.comp df.injective

end Q473.CE74.BC2470
#print axioms Q473.CE74.BC2470.big_at_lift