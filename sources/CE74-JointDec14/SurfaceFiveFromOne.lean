import Q473Plus.Surface.SurfacePeriod
import Q473Plus.Surface.Five

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem surface_period_five_from_one {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates 5 (Fin 4) A.Points)
    (sub : (LayerCoordinates.representation (Gal K) C).range ≤ standardFour ℤ_[5])
    (op : IsOpen {g : standardFour ℤ_[5] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range})
    (analytic : GeometricUniformisation) (ref : FreeLieReferences 5)
    (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      (∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety 5 h) = 5^(4*r*2^h-7*L+1+correction 5 L h)) ∧
      ∀ s : ℕ, (∀ h : ℕ, 0 < h →
        (Nat.log 5 (Nat.card (PrimaryTower B.variety 5 (h+s))) : ℤ) - (4:ℤ)*r*2^(h+s) =
        (Nat.log 5 (Nat.card (PrimaryTower B.variety 5 h)) : ℤ) - (4:ℤ)*r*2^h) ↔
          (4 * 5 ^ (L-2)) ∣ s := by
  have ord : orderOf (2 : ZMod (5^(L-1))) = 4 * 5 ^ (L-2) := by
    have e : L - 1 = L - 2 + 1 := by omega
    rw [e, order_five_power]
  have result := surface_period_from_one C sub op analytic ref (by decide : 5 ≤ 5) L hL
  rw [ord] at result
  exact result

end Q473Plus.Surface
