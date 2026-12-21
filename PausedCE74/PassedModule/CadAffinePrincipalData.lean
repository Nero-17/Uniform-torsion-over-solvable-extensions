import Q473Plus.Cad.BettiCharts

open Set
namespace Q473Plus.Cad

theorem affine_principal_data {F R k C X : Type} [Field F] [Countable F]
    [CommRing R] [Field k] [TopologicalSpace C] {n : ℕ}
    (q : MvPolynomial (Fin n) F →+* R) (sur : Function.Surjective q)
    (pt : X → C) (Z U : Set C) (op : IsOpen U)
    (ev : C → R →+* k)
    (sep : ∀ r : R, (∀ z ∈ Z ∩ U, ev z r = 0) → r = 0)
    (closed : ∀ r : R, IsClosed {z | ev z r = 0}) :
    Countable R ∧
    ∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ _h : pt x ∈ Z ∩ U, ev (pt x) r ≠ 0 := by
  refine ⟨sur.countable, ?_⟩
  intro r hr
  refine ⟨U ∩ {z | ev z r = 0}ᶜ, op.inter (closed r).isOpen_compl, ?_, ?_⟩
  · by_contra empty
    apply hr
    apply sep r
    intro z hz
    by_contra ne
    exact empty ⟨z,hz.1,hz.2,ne⟩
  · intro x hx
    exact ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩

end Q473Plus.Cad
