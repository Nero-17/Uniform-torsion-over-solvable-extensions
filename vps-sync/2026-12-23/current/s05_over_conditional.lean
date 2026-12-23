import Mathlib

namespace Q473.Over1506

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def reduceVec (d : ℕ) : (ι → ℤ) →+ (ι → ZMod d) where
  toFun x i := (x i : ZMod d)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Base basis columns in the extension basis form M. In base coordinates
the extension thus has numerators adj(M) y over the signed denominator det M. -/
def numerators (M : Matrix ι ι ℤ) : AddSubgroup (ι → ℤ) :=
  M.adjugate.mulVecLin.toAddMonoidHom.range

theorem numerator_identity (M : Matrix ι ι ℤ) (y : ι → ℤ) :
    M.mulVec (M.adjugate.mulVec y) = M.det • y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem recovery (M : Matrix ι ι ℤ) :
    ((numerators M).map (reduceVec M.det.natAbs)).comap (reduceVec M.det.natAbs) =
      numerators M := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have hz : ∀ i, M.det ∣ (x - y) i := by
      intro i
      have hi : (y i : ZMod M.det.natAbs) = (x i : ZMod M.det.natAbs) := congrFun he i
      have hd : (M.det.natAbs : ℤ) ∣ (x - y) i := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        simp [hi]
      rw [Int.natCast_natAbs] at hd
      rcases le_total 0 M.det with hp | hn
      · rwa [abs_of_nonneg hp] at hd
      · rw [abs_of_nonpos hn] at hd
        simpa using hd
    choose z h using hz
    have hx : x - y = M.det • z := by
      funext i
      simpa using h i
    have hm : x - y ∈ numerators M := by
      refine ⟨M.mulVec z, ?_⟩
      change M.adjugate.mulVec (M.mulVec z) = x - y
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, hx]
    simpa using (numerators M).add_mem hm hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Exhaustive search at a fixed positive index is finite. -/
theorem finite_search (d : ℕ) [NeZero d] :
    (Set.univ : Set (AddSubgroup (ι → ZMod d))).Finite := by
  classical
  letI : Finite (AddSubgroup (ι → ZMod d)) :=
    Finite.of_injective (fun H => (H : Set (ι → ZMod d)))
      (by intro A B e; ext x; exact Set.ext_iff.mp e x)
  exact Set.finite_univ

theorem coverage (G H M : Matrix ι ι ℤ) (hg : 0 < G.det)
    (gram : G = M.transpose * H * M) :
    G.det.natAbs = M.det.natAbs ^ 2 * H.det.natAbs ∧
    ∃ d ∈ Finset.Icc 1 G.det.natAbs, d ^ 2 ≤ G.det.natAbs ∧
      d = M.det.natAbs ∧ ∃ S : AddSubgroup (ι → ZMod d),
        S.comap (reduceVec d) = numerators M := by
  have eq : G.det.natAbs = M.det.natAbs ^ 2 * H.det.natAbs := by
    rw [gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Int.natAbs_mul, Int.natAbs_mul]
    ring
  have pos : 0 < G.det.natAbs := Int.natAbs_pos.mpr hg.ne'
  rw [eq] at pos
  have hp : 0 < M.det.natAbs ^ 2 := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at pos
  have hq : 0 < H.det.natAbs := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at pos
  have bound : M.det.natAbs ^ 2 ≤ G.det.natAbs := by
    rw [eq]
    exact Nat.le_mul_of_pos_right _ hq
  have hd : 0 < M.det.natAbs := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hp
  refine ⟨eq, M.det.natAbs, Finset.mem_Icc.mpr ⟨hd, ?_⟩, bound, rfl,
    (numerators M).map (reduceVec M.det.natAbs), recovery M⟩
  exact le_trans (by nlinarith : M.det.natAbs ≤ M.det.natAbs ^ 2) bound

end Q473.Over1506
