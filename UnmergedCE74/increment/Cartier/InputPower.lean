import RealPower

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem subscheme_chart_power {P : Scheme.{0}} (J K H : P.IdealSheafData)
    (U : P.affineOpens) (W : J.subscheme.affineOpens)
    (h : W.1 ≤ J.subschemeι ⁻¹ᵁ U.1) (N : ℕ)
    (eqn : (K.ideal U) ^ (2 * N) ⊔ J.ideal U = H.ideal U ⊔ J.ideal U) :
    ((K.comap J.subschemeι) ^ (2 * N)).ideal W = (H.comap J.subschemeι).ideal W := by
  refine family_ideal_power_chart J.subschemeι (K.comap J.subschemeι) H U W h
    (K.ideal U) N (K.cartier473_pull J.subschemeι U W h) ?_
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact eqn

theorem subscheme_input_cartier {P Y : Scheme.{0}} (J K H : P.IdealSheafData)
    (f : J.subscheme ⟶ Y) [Smooth f] [AlgebraicGeometry.IsIntegral Y]
    (N : ℕ) (hN : 0 < N)
    (avoids : ∀ C ∈ irreducibleComponents J.subscheme,
      ¬ C ⊆ ((H.comap J.subschemeι).support : Set J.subscheme))
    (tests : ∀ x : J.subscheme, ∃ U : P.affineOpens, J.subschemeι x ∈ U.1 ∧
      (K.ideal U) ^ (2 * N) ⊔ J.ideal U = H.ideal U ⊔ J.ideal U ∧
      ∃ s : Γ(P, U.1), H.ideal U = Ideal.span {s})
    (p : J.subscheme) (V : J.subscheme.affineOpens) (hp : p ∈ V.1) :
    ∃ a : J.subscheme.presheaf.stalk p,
      Ideal.map (J.subscheme.presheaf.germ V.1 p hp).hom
        ((K.comap J.subschemeι).ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : J.subscheme.presheaf.stalk p => a * t) := by
  refine pullback_cartier_chartwise f J.subschemeι (K.comap J.subschemeι)
    H N hN avoids ?_ p V hp
  intro x
  obtain ⟨U, hx, eqn, s, hs⟩ := tests x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
    J.subscheme.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (J.subschemeι ⁻¹ᵁ U.1 : J.subscheme.Opens) from hx)
      (J.subschemeι ⁻¹ᵁ U.1).isOpen
  refine ⟨U, ⟨W, hW⟩, hxW, hsub,
    subscheme_chart_power J K H U ⟨W, hW⟩ hsub N eqn, s, ?_⟩
  intro t
  rw [hs, Ideal.mem_span_singleton]

end Cartier473
