import GermIdeal04
import AmbientImmersion

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem marked_divisor_power {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (H : P.IdealSheafData) (U : P.affineOpens) (W : X.affineOpens)
    (h : W.1 ≤ i ⁻¹ᵁ U.1) (N : ℕ)
    (eqn : ((d ≫ i).ker.ideal U) ^ (2 * N) ⊔ i.ker.ideal U =
      H.ideal U ⊔ i.ker.ideal U) :
    (d.ker ^ (2 * N)).ideal W = (H.comap i).ideal W := by
  have result := marked_ambient_power d i H U W h N eqn
  rw [closed_composite_ker_pull d i] at result
  exact result

theorem marked_divisor_cartier {D X Y P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ Y) [Smooth f] [AlgebraicGeometry.IsIntegral Y]
    (H : P.IdealSheafData) (N : ℕ) (hN : 0 < N)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (tests : ∀ x : X, ∃ U : P.affineOpens, i x ∈ U.1 ∧
      ((d ≫ i).ker.ideal U) ^ (2 * N) ⊔ i.ker.ideal U = H.ideal U ⊔ i.ker.ideal U ∧
      ∃ s : Γ(P, U.1), H.ideal U = Ideal.span {s})
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (d.ker.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  have result := marked_ambient_cartier d i f H N hN avoids tests p V hp
  rw [closed_composite_ker_pull d i] at result
  exact result

end Cartier473
