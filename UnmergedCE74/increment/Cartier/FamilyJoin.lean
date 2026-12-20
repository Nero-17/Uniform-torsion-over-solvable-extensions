import Cartier473Hyperplane

open AlgebraicGeometry CategoryTheory

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem pullback_cartier_chartwise {X Y P : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (N : ℕ) (hN : 0 < N)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (tests : ∀ x : X, ∃ U : P.affineOpens, ∃ W : X.affineOpens,
      x ∈ W.1 ∧ W.1 ≤ i ⁻¹ᵁ U.1 ∧
      (I ^ (2 * N)).ideal W = (H.comap i).ideal W ∧
      ∃ s : Γ(P, U.1), ∀ t : Γ(P, U.1), t ∈ H.ideal U ↔ s ∣ t)
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  haveI : AlgebraicGeometry.IsReduced X := reduced_of_smooth f
  obtain ⟨U, W, hw, hsub, hpow, s, hdvd⟩ := tests p
  have hs : H.ideal U = Ideal.span {s} := by
    ext t
    rw [Ideal.mem_span_singleton]
    exact hdvd t
  have hprincipal : ∃ r : Γ(X, W.1), (H.comap i).ideal W = Ideal.span {r} :=
    ⟨_, H.cartier473_pull_span i U W hsub s hs⟩
  obtain ⟨r, hr⟩ := hprincipal
  apply Q473Plus.Effect.Payload.HilbertGroup.cartier_of_power_local _
    (2 * N) (by omega) (X.presheaf.germ W.1 p hw r)
  · exact germ_mul_injective_of_dense_units X W.1 r _
      (dense_off_support X (H.comap i) avoids)
      (unit_off_support X (H.comap i) W r hr) p hw
  · exact I.cartier473_germ_pow_span (U := W) (V := V) hw hp (2 * N) r
      (hpow.trans hr)

end Cartier473

