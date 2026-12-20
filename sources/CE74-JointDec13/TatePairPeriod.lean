import PolarFour
import OpenFour
import Q473Plus.Surface.SurfacePeriod

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem surface_period_of_tate_pair {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (pair : fullTate A.Points p → fullTate A.Points p → ℤ_[p])
    (basis : ∀ a b, pair a b = standardPair (tateCoord C a) (tateCoord C b))
    (equivariance : ∀ g : Gal K, ∃ μ : ℤ_[p], ∀ a b,
      pair (actTate g a) (actTate g b) = μ * pair a b)
    (near : {g : standardFour ℤ_[p] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range}
      ∈ 𝓝 (1 : standardFour ℤ_[p]))
    (analytic : GeometricUniformisation) (ref : FreeLieReferences p)
    (hp : 5 ≤ p) (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      (∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety p h) = p^(4*r*2^h-7*L+1+correction p L h)) ∧
      ∀ s : ℕ, (∀ h : ℕ, 0 < h →
        (Nat.log p (Nat.card (PrimaryTower B.variety p (h+s))) : ℤ) - (4:ℤ)*r*2^(h+s) =
        (Nat.log p (Nat.card (PrimaryTower B.variety p h)) : ℤ) - (4:ℤ)*r*2^h) ↔
          orderOf (2 : ZMod (p^(L-1))) ∣ s := by
  exact surface_period_from_one C (polarFour_range C pair basis equivariance)
    (open_four_of_nhds_one C near) analytic ref hp L hL

end Q473Plus.Surface


