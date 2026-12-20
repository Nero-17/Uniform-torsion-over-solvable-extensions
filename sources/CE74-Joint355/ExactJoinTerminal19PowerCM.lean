import Q473.DepthBridge.FinitePowers
import Q473.ModelBridge.RationalHomology
import Q473.Main.Family

namespace Q473Plus.Lie
open Q473.Variety Q473.DepthBridge Q473.Main CategoryTheory AlgebraicGeometry

theorem terminal19_power_nonCM {K : Type} [Field K] {A : AbelianVariety K}
    {g : ℕ} (P : FinitePower A g) (hA : NoGeometricCMFactor A) :
    NoGeometricCMFactor P.variety := by
  intro B cm f hf
  obtain ⟨u, hu, huf⟩ := hf
  apply DFunLike.ext _ _
  intro x
  apply P.points.injective
  funext j
  refine (P.proj_apply j (f x)).symm.trans (Eq.trans ?_ (P.proj_apply j 0))
  have hzero : (P.proj j).pts.comp f = 0 := by
    apply hA B cm
    let v : P.variety.obj ⟶ A.obj := (P.proj j).app P.variety.obj (𝟙 P.variety.obj)
    refine ⟨u ≫ v.left, ?_, ?_⟩
    · rw [Category.assoc, v.w, hu]
    · intro y
      let m : geometricSpec K ⟶ P.variety.obj := f y
      have hn := (P.proj j).natural m (𝟙 P.variety.obj)
      have hm : P.variety.restrict m (𝟙 P.variety.obj) = f y := Category.comp_id m
      rw [hm] at hn
      have eq := congrArg (fun a : geometricSpec K ⟶ A.obj => a.left) hn
      exact eq.trans (by
        change (show geometricSpec K ⟶ P.variety.obj from f y).left ≫ v.left = _
        exact (congrArg (fun z => z ≫ v.left) (huf y)).trans (Category.assoc _ _ _))
  exact (DFunLike.congr_fun hzero x).trans (map_zero (P.proj j).pts).symm

end Q473Plus.Lie


