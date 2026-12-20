import ChartCover

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem pullback_cartier_of_chart_tests {X Y P : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (N : ℕ) (hN : 3 ≤ N) (heq : I ^ (2 * N) = H.comap i)
    (avoids : ∀ C ∈ irreducibleComponents X, ∃ x ∈ C, x ∉ (H.comap i).support)
    {ι : Type*} (U : ι → P.affineOpens) (s : ∀ j, Γ(P, (U j).1))
    (cover : ∀ p : P, ∃ j, p ∈ (U j).1)
    (test : ∀ j, ∀ t : Γ(P, (U j).1), t ∈ H.ideal (U j) ↔ s j ∣ t)
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  refine pullback_power_cartier f i I H N (by omega) heq ?_ ?_ p V hp
  · intro C hC hsub
    obtain ⟨x, hx, hoff⟩ := avoids C hC
    exact hoff (hsub hx)
  · apply charts_of_cover H U s cover
    intro j
    ext t
    rw [Ideal.mem_span_singleton]
    exact test j t

end Cartier473
