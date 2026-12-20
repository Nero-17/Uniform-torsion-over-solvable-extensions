import Cartier473Final
import Cartier473Pull

open AlgebraicGeometry CategoryTheory

namespace Cartier473

/-- On the smooth source, test the power equality against the pullback of
the ambient hyperplane ideal. The output chart can be chosen independently
of the ambient chart carrying the hyperplane equation. -/
theorem pullback_power_cartier {X Y P : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (N : ℕ) (hN : 0 < N) (heq : I ^ (2 * N) = H.comap i)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (charts : ∀ p : P, ∃ U : P.affineOpens, p ∈ U.1 ∧
      ∃ s : Γ(P, U.1), H.ideal U = Ideal.span {s})
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  refine hyperplane_power_cartier f I (H.comap i) N hN heq avoids ?_ p V hp
  intro x
  obtain ⟨U, hx, s, hs⟩ := charts (i x)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (i ⁻¹ᵁ U.1 : X.Opens) from hx) (i ⁻¹ᵁ U.1).isOpen
  exact ⟨⟨W, hW⟩, hxW, _, H.cartier473_pull_span i U ⟨W, hW⟩ hsub s hs⟩

end Cartier473
 
