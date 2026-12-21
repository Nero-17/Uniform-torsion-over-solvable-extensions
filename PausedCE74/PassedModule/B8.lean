import TateGeo89
import TateGeo140

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

theorem residuePairB8 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A B : AbelianVariety K} (P : BinaryProduct A B)
    (W : FinitePower P.variety 4) (U : PullbackModel W.variety (residueSpecMap K L))
    {C D : Type*} [AddCommGroup C] [AddCommGroup D] (ext : C →+ D) (p : ℕ)
    (b : ∀ k : ℕ, ↥(division A.Points (p^k)) →+ ↥(division B.Points (p^k)) →+ C)
    (slot : ∀ k (a : division A.Points (p^(k+1))) (d : division B.Points (p^(k+1)))
      (u : division A.Points (p^k)) (v : division B.Points (p^k)),
      u.val = p • a.val → v.val = d.val → b (k+1) a d = b k u v)
    (x y : {z : (n : ℕ) → ↥(division U.variety.Points (p^n)) //
      ∀ n, (z n).val = p • (z (n+1)).val}) (m : ℕ) :
    p • ext (geo72Pair P W (p^(m+1)) (b (m+1))
      (residueLevel138 U (p^(m+1)) (x.val (m+1)))
      (residueLevel138 U (p^(m+1)) (y.val (m+1)))) =
    ext (geo72Pair P W (p^m) (b m)
      (residueLevel138 U (p^m) (x.val m)) (residueLevel138 U (p^m) (y.val m))) := by
  rw [← map_nsmul]
  apply congrArg ext
  refine geo89Step P W p b (p • AddMonoidHom.id C) ?_
    (compatibleResidue140 U p x).val (compatibleResidue140 U p y).val
    (compatibleResidue140 U p x).property (compatibleResidue140 U p y).property m
  intro k a d u v hu hv
  change p • b (k+1) a d = b k u v
  rw [← map_nsmul]
  exact slot k a (p • d) u v hu hv

end Q473Plus
