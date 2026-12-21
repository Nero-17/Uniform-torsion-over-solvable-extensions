import TateNative90Tower
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

variable {K : Type} [Field K] (A : AbelianVariety K) (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "Layer" => Quot (multiple90 (M := geometricTate A p) p m)

noncomputable def layerAction90 (s : Gal K) : Layer → Layer :=
  Quot.lift (fun x => Quot.mk _ (primaryGaloisRep A p s x)) (by
    intro x y h
    obtain ⟨z, hz⟩ := h
    apply Quot.sound
    refine ⟨primaryGaloisRep A p s z, ?_⟩
    rw [← map_sub, hz, map_nsmul])

theorem layerOne90 (q : Layer) : layerAction90 A p m 1 q = q := by
  refine Quot.inductionOn q ?_
  intro x
  change Quot.mk (multiple90 (M := geometricTate A p) p m)
    (primaryGaloisRep A p 1 x) = Quot.mk _ x
  rw [map_one]
  rfl

theorem layerMul90 (s t : Gal K) (q : Layer) :
    layerAction90 A p m (s*t) q = layerAction90 A p m s (layerAction90 A p m t q) := by
  refine Quot.inductionOn q ?_
  intro x
  change Quot.mk (multiple90 (M := geometricTate A p) p m)
    (primaryGaloisRep A p (s*t) x) = Quot.mk _ (primaryGaloisRep A p s (primaryGaloisRep A p t x))
  rw [map_mul]
  rfl
end Q473Plus.Effect.RankTables
