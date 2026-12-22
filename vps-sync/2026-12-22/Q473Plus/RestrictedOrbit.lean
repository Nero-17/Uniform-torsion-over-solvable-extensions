import Q473Plus.SpecOrbitCover
namespace Q473Plus
variable {G X Y k : Type} [Group G] [MulAction G X] [Field k] [Algebra ℚ k]
def RestrictedOrbit (G k : Type) [Group G] [MulAction G X] [Field k] (q : X → Y) : Prop :=
  ∃ (U V : Type) (_ : MulAction G U) (π : U → V)
      (a : X ↪ U) (b : Y ↪ V),
    SpecOrbitCover G k π ∧
    (∀ x, π (a x) = b (q x)) ∧
    (∀ (g : G) x, a (g • x) = g • a x) ∧
    ∀ u y, π u = b y → ∃ x, a x = u

theorem RestrictedOrbit.orbit [Finite G] [IsAlgClosed k] {q : X → Y}
    (h : RestrictedOrbit G k q) :
    Function.Surjective q ∧ ∀ x z, q x = q z ↔ ∃ g : G, g • x = z := by
  obtain ⟨U,V,act,π,a,b,cover,square,move,lift⟩ := h
  obtain ⟨sur,orb⟩ := cover.affine.orbit
  constructor
  · intro y
    obtain ⟨u,hu⟩ := sur (b y)
    obtain ⟨x,rfl⟩ := lift u y hu
    exact ⟨x,b.injective ((square x).symm.trans hu)⟩
  intro x z
  rw [← b.injective.eq_iff,← square,← square,orb]
  exact exists_congr fun g => by rw [← move,a.injective.eq_iff]
end Q473Plus
