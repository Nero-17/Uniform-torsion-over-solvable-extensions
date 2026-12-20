import TateGeo64
import Q473TateFiber5
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Cad.LevelThree Q473Plus.Cad.TateFrame
variable {K E W : Type} [Field K] [Field E] (e : K ≃+* E)
  (A : AbelianVariety K) (N : ℕ)
  (pair : ↥(division A.Points N) → ↥(division A.Points N) → W)

noncomputable def pair75 (x y : ↥(division (model43 e A).variety.Points N)) : W :=
  pair ((division64 e A N).symm x) ((division64 e A N).symm y)

theorem pair75_apply (x y : ↥(division A.Points N)) :
    pair75 e A N pair (division64 e A N x) (division64 e A N y) = pair x y := by
  simp only [pair75, AddEquiv.symm_apply_apply]

theorem pair75_action [Mul W] (χ : Field.absoluteGaloisGroup K →* MulAut W)
    (equiv : ∀ σ x y, pair (tower74_rep A N σ x) (tower74_rep A N σ y) =
      χ σ (pair x y)) (τ : Field.absoluteGaloisGroup E)
    (x y : ↥(division (model43 e A).variety.Points N)) :
    pair75 e A N pair (tower74_rep (model43 e A).variety N τ x)
      (tower74_rep (model43 e A).variety N τ y) =
      χ ((gal20 e).symm τ) (pair75 e A N pair x y) := by
  obtain ⟨σ, rfl⟩ := (gal20 e).surjective τ
  simp only [pair75, division64_inverse_action, MulEquiv.symm_apply_apply, equiv]

theorem pair75_nondegenerate [One W] (nd : fiberNondegenerate pair) :
    fiberNondegenerate (pair75 e A N pair) := by
  constructor
  · intro x hx
    obtain ⟨a, rfl⟩ := (division64 e A N).surjective x
    have ha := nd.1 a (fun b => (pair75_apply e A N pair a b).symm.trans
      (hx (division64 e A N b)))
    rw [ha, map_zero]
  · intro y hy
    obtain ⟨b, rfl⟩ := (division64 e A N).surjective y
    have hb := nd.2 b (fun a => (pair75_apply e A N pair a b).symm.trans
      (hy (division64 e A N a)))
    rw [hb, map_zero]

end Q473Plus.Effect.RankTables
