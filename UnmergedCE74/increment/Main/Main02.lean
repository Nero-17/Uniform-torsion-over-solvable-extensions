import SurfaceFiveFromOne
import PolarFour
import OpenFour
import Q473Plus.Surface.SurfacePeriod

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter Topology
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem surface_five_all_exponents_of_tate_pair {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates 5 (Fin 4) A.Points)
    (pair : fullTate A.Points 5 → fullTate A.Points 5 → ℤ_[5])
    (basis : ∀ a b, pair a b = standardPair (tateCoord C a) (tateCoord C b))
    (equivariance : ∀ g : Gal K, ∃ μ : ℤ_[5], ∀ a b,
      pair (actTate g a) (actTate g b) = μ * pair a b)
    (near : {g : standardFour ℤ_[5] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range}
      ∈ 𝓝 (1 : standardFour ℤ_[5]))
    (analytic : GeometricUniformisation) (ref : FreeLieReferences 5)
    (a : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      (∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety 5 h) = 5^(4*r*2^h-7*(a+2)+1+correction 5 (a+2) h)) ∧
      ∀ s : ℕ, (∀ h : ℕ, 0 < h →
        (Nat.log 5 (Nat.card (PrimaryTower B.variety 5 (h+s))) : ℤ) - (4:ℤ)*r*2^(h+s) =
        (Nat.log 5 (Nat.card (PrimaryTower B.variety 5 h)) : ℤ) - (4:ℤ)*r*2^h) ↔
          (4 * 5 ^ a) ∣ s := by
  simpa only [Nat.add_sub_cancel] using
    surface_period_five_from_one C (polarFour_range C pair basis equivariance)
      (open_four_of_nhds_one C near) analytic ref (a+2) (by omega)

end Q473Plus.Surface
