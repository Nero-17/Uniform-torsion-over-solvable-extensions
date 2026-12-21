import FamilyQuotient
import FamilyJoin

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem family_ideal_power_chart {X P : Scheme.{0}} (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (U : P.affineOpens) (W : X.affineOpens) (h : W.1 ≤ i ⁻¹ᵁ U.1)
    (K : Ideal Γ(P, U.1)) (N : ℕ)
    (divisor : I.ideal W = Ideal.map (i.appLE U.1 W.1 h).hom K)
    (eqn : K ^ (2 * N) ⊔ i.ker.ideal U = H.ideal U ⊔ i.ker.ideal U) :
    (I ^ (2 * N)).ideal W = (H.comap i).ideal W := by
  change (I.ideal W) ^ (2 * N) = _
  exact family_chart_power_of_divisor i I H U W h K N divisor eqn

theorem family_ambient_cartier {X Y P : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData) (N : ℕ) (hN : 0 < N)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (tests : ∀ x : X, ∃ U : P.affineOpens, ∃ W : X.affineOpens,
      x ∈ W.1 ∧ ∃ h : W.1 ≤ i ⁻¹ᵁ U.1, ∃ K : Ideal Γ(P, U.1),
        I.ideal W = Ideal.map (i.appLE U.1 W.1 h).hom K ∧
        K ^ (2 * N) ⊔ i.ker.ideal U = H.ideal U ⊔ i.ker.ideal U ∧
        ∃ s : Γ(P, U.1), H.ideal U = Ideal.span {s})
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  refine pullback_cartier_chartwise f i I H N hN avoids ?_ p V hp
  intro x
  obtain ⟨U, W, hx, h, K, hK, eqn, s, hs⟩ := tests x
  refine ⟨U, W, hx, h, family_ideal_power_chart i I H U W h K N hK eqn, s, ?_⟩
  intro t
  rw [hs, Ideal.mem_span_singleton]

end Cartier473
