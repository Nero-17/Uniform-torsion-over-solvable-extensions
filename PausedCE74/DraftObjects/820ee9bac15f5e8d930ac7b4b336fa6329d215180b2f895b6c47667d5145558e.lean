import SurfaceFiveFromOne
import Q473Plus.Surface.Five

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem surface_five_eventual_period {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates 5 (Fin 4) A.Points)
    (sub : (LayerCoordinates.representation (Gal K) C).range ≤ standardFour ℤ_[5])
    (op : IsOpen {g : standardFour ℤ_[5] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range})
    (analytic : GeometricUniformisation) (ref : FreeLieReferences 5)
    (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      (∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety 5 h) = 5^(4*r*2^h-7*L+1+correction 5 L h)) ∧
      ∀ s : ℕ, (∀ᶠ h : ℕ in atTop,
        (Nat.log 5 (Nat.card (PrimaryTower B.variety 5 (h+s))) : ℤ) - (4:ℤ)*r*2^(h+s) =
        (Nat.log 5 (Nat.card (PrimaryTower B.variety 5 h)) : ℤ) - (4:ℤ)*r*2^h) ↔
          (4 * 5 ^ (L-2)) ∣ s := by
  filter_upwards [surface_period_five_from_one C sub op analytic ref L hL] with r hr
  obtain ⟨E, fin, nf, B, cardinality, periods⟩ := hr
  refine ⟨E, fin, nf, B, cardinality, ?_⟩
  intro s
  constructor
  · intro eventual
    obtain ⟨N, hN⟩ := eventually_atTop.1 eventual
    apply (periods s).mp
    intro h hh
    have pos : 0 < 4 * 5 ^ (L - 2) := by positivity
    have large : N ≤ h + 4 * 5 ^ (L - 2) * N := by
      have bound := Nat.mul_le_mul_right N (show 1 ≤ 4 * 5 ^ (L - 2) from pos)
      rw [one_mul] at bound
      omega
    have shift := (periods (4 * 5 ^ (L - 2) * N)).mpr (dvd_mul_right _ _)
    have eq := hN _ large
    rw [show h + 4 * 5 ^ (L - 2) * N + s = h + s + 4 * 5 ^ (L - 2) * N by omega,
      shift (h + s) (by omega), shift h hh] at eq
    exact eq
  · intro hs
    exact eventually_atTop.2 ⟨1, fun h hh => (periods s).mpr hs h (by omega)⟩

end Q473Plus.Surface
