import Q473Plus.Effect.GroundDegree
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge
variable {K : Type} [Field K] {A : AbelianVariety K}
  (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)

noncomputable def fourInc (i : Fin 4) : GroundMap A P.variety :=
  ![P.inl.comp B.inl, P.inl.comp B.inr, P.inr.comp B.inl, P.inr.comp B.inr] i

noncomputable def fourProj (i : Fin 4) : GroundMap P.variety A :=
  ![B.fst.comp P.fst, B.snd.comp P.fst, B.fst.comp P.snd, B.snd.comp P.snd] i

theorem four_split (i j : Fin 4) (x : A.Points) :
    (fourProj B P i).pts ((fourInc B P j).pts x) = if i = j then x else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [fourProj, fourInc, B.fst_apply, B.snd_apply, B.inl_apply, B.inr_apply,
      P.fst_apply, P.snd_apply, P.inl_apply, P.inr_apply]

private theorem two_sum (x : B.variety.Points) :
    B.inl.pts (B.fst.pts x) + B.inr.pts (B.snd.pts x) = x := by
  apply B.points.injective
  rw [map_add, B.inl_apply, B.inr_apply, B.fst_apply, B.snd_apply]
  ext <;> simp

theorem four_sum (x : P.variety.Points) :
    ∑ i : Fin 4, (fourInc B P i).pts ((fourProj B P i).pts x) = x := by
  rw [Fin.sum_univ_four]
  change P.inl.pts (B.inl.pts (B.fst.pts (P.fst.pts x))) +
    P.inl.pts (B.inr.pts (B.snd.pts (P.fst.pts x))) +
    P.inr.pts (B.inl.pts (B.fst.pts (P.snd.pts x))) +
    P.inr.pts (B.inr.pts (B.snd.pts (P.snd.pts x))) = x
  rw [add_assoc, ← map_add, ← map_add, two_sum B, two_sum B, two_sum P]

end Q473Plus.Effect.RankTables
