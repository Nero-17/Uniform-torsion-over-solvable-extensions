import TateNative90Galois
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

variable {K : Type} [Field K] (A : AbelianVariety K) (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "Layer" => Quot (multiple90 (M := geometricTate A p) p m)
theorem lowerAction90 (s : Gal K)
    (q : Quot (multiple90 (M := geometricTate A p) p (m+1))) :
    lower90 p m (layerAction90 A p (m+1) s q) =
      layerAction90 A p m s (lower90 p m q) := by
  refine Quot.inductionOn q ?_
  intro x
  rfl

theorem lowerFixed90 (J : Subgroup (Gal K))
    (q : Quot (multiple90 (M := geometricTate A p) p (m+1)))
    (h : ∀ s ∈ J, layerAction90 A p (m+1) s q = q) :
    ∀ s ∈ J, layerAction90 A p m s (lower90 p m q) = lower90 p m q := by
  intro s hs
  rw [← lowerAction90, h s hs]

theorem lowerOrbit90 (J : Subgroup (Gal K))
    (q : Quot (multiple90 (M := geometricTate A p) p (m+1))) :
    lower90 p m '' {u | ∃ s ∈ J, layerAction90 A p (m+1) s q = u} =
      {v | ∃ s ∈ J, layerAction90 A p m s (lower90 p m q) = v} := by
  ext v
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, (lowerAction90 A p m s q).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, lowerAction90 A p m s q⟩
end Q473Plus.Effect.RankTables
