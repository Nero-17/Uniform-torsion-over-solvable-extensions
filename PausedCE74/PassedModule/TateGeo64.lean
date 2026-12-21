import TateGeo43
import Stab
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Cad.LevelThree
variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)
  (A : AbelianVariety K) (N : ℕ)

noncomputable def division64 :
    ↥(division A.Points N) ≃+ ↥(division (model43 e A).variety.Points N) where
  toFun x := ⟨points43 e A x.val, by
    change N • points43 e A x.val = 0
    rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]⟩
  invFun y := ⟨(points43 e A).symm y.val, by
    change N • (points43 e A).symm y.val = 0
    rw [← map_nsmul, show N • y.val = 0 from y.property, map_zero]⟩
  left_inv x := Subtype.ext ((points43 e A).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((points43 e A).apply_symm_apply y.val)
  map_add' x y := Subtype.ext ((points43 e A).map_add x.val y.val)

theorem division64_apply (x : ↥(division A.Points N)) :
    (division64 e A N x).val = points43 e A x.val := rfl

theorem division64_symm_apply (y : ↥(division (model43 e A).variety.Points N)) :
    ((division64 e A N).symm y).val = (points43 e A).symm y.val := rfl

theorem division64_action (σ : Field.absoluteGaloisGroup K)
    (x : ↥(division A.Points N)) :
    division64 e A N (tower74_rep A N σ x) =
      tower74_rep (model43 e A).variety N (gal20 e σ) (division64 e A N x) := by
  apply Subtype.ext
  exact points43_equivariant e A σ x.val

theorem division64_inverse_action (σ : Field.absoluteGaloisGroup K)
    (y : ↥(division (model43 e A).variety.Points N)) :
    (division64 e A N).symm (tower74_rep (model43 e A).variety N (gal20 e σ) y) =
      tower74_rep A N σ ((division64 e A N).symm y) := by
  apply (division64 e A N).injective
  rw [AddEquiv.apply_symm_apply, division64_action, AddEquiv.apply_symm_apply]

end Q473Plus.Effect.RankTables
