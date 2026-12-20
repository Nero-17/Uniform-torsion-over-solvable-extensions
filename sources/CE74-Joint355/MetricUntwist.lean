import Q473Plus.Effect.RosatiData
import Q473Plus.Effect.RatEmbed

namespace Q473Plus.Effect.RankTables
open Q473Plus.Effect.Coleman Module Matrix

theorem untwist_homology_det {R : Type} [NormedRing R] [StarRing R]
    (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L) (tr : L →+ ℤ)
    {k : ℕ} (b : Basis (Fin k) ℤ L) :
    (Matrix.of fun i j => tr (b i * b j)).det.natAbs ≤
      (Matrix.of fun i j => rosatiForm L hs tr (b i) (b j)).det.natAbs := by
  let P := Matrix.of fun i j => b.equivFun (rosatiAdj L hs (b i)) j
  let M := Matrix.of fun i j => tr (b i * b j)
  have expand (i : Fin k) : (∑ j, P i j • b j) = rosatiAdj L hs (b i) :=
    b.sum_repr _
  have square : P * P = 1 := by
    ext i j
    have h := congrArg (fun x => b.equivFun (rosatiAdj L hs x) j) (expand i)
    have invol : rosatiAdj L hs (rosatiAdj L hs (b i)) = b i :=
      Subtype.ext (star_star (b i).val)
    rw [invol] at h
    simp only [map_sum, map_zsmul, Finset.sum_apply, 
       Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h.trans (by simp [eq_comm])
  have unit : P.det.natAbs = 1 := by
    have e := congrArg (fun A => (Matrix.det A).natAbs) square
    simp only [Matrix.det_mul,Int.natAbs_mul,Matrix.det_one,Int.natAbs_one] at e
    have pos : 0 < P.det.natAbs := Nat.pos_of_ne_zero (by intro h; simp [h] at e)
    exact Nat.le_antisymm (e ▸ Nat.le_mul_of_pos_right _ pos : P.det.natAbs ≤ 1) pos
  have gram : (Matrix.of fun i j => rosatiForm L hs tr (b i) (b j)) = P * M := by
    ext i j
    change tr (rosatiAdj L hs (b i) * b j) = _
    rw [← expand, Finset.sum_mul, map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_mul_assoc, map_zsmul, smul_eq_mul]
    rfl
  rw [gram,Matrix.det_mul,Int.natAbs_mul,unit,one_mul]

end Q473Plus.Effect.RankTables

