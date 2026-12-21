import Legendre473SecantPairUniqueLift

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra ℚ K] {b c : Bool}

theorem chartPairFieldOverlap473 (p : Chart b →ₐ[ℚ] K) (q : Chart c →ₐ[ℚ] K)
    (i j : (chartPairPullbackCover b c).I₀)
    (a : Spec (.of K) ⟶ (chartPairPullbackCover b c).X i)
    (v : Spec (.of K) ⟶ (chartPairPullbackCover b c).X j)
    (ha : a ≫ (chartPairPullbackCover b c).f i = chartPairFieldPoint473 p q)
    (hv : v ≫ (chartPairPullbackCover b c).f j = chartPairFieldPoint473 p q) :
    ∃! w : Spec (.of K) ⟶ pullback ((chartPairPullbackCover b c).f i)
        ((chartPairPullbackCover b c).f j),
      w ≫ pullback.fst _ _ = a ∧ w ≫ pullback.snd _ _ = v := by
  refine ⟨pullback.lift a v (ha.trans hv.symm), ⟨by simp, by simp⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact hw
  · rw [pullback.lift_snd]
    exact hw'

theorem chartPairCommonValue473 (p : Chart b →ₐ[ℚ] K) (q : Chart c →ₐ[ℚ] K)
    {Y : Scheme.{0}} (F : ∀ i, (chartPairPullbackCover b c).X i ⟶ Y)
    (agree : ∀ i j, pullback.fst ((chartPairPullbackCover b c).f i)
        ((chartPairPullbackCover b c).f j) ≫ F i =
      pullback.snd ((chartPairPullbackCover b c).f i)
        ((chartPairPullbackCover b c).f j) ≫ F j) :
    ∃! y : Spec (.of K) ⟶ Y, ∀ i (a : Spec (.of K) ⟶ (chartPairPullbackCover b c).X i),
      a ≫ (chartPairPullbackCover b c).f i = chartPairFieldPoint473 p q → a ≫ F i = y := by
  obtain ⟨i, a, ha, _⟩ := chartPairUniqueLift473 p q
  refine ⟨a ≫ F i, ?_, ?_⟩
  · intro j v hv
    obtain ⟨w, ⟨hw, hw'⟩, _⟩ := chartPairFieldOverlap473 p q j i v a hv ha
    have h := congrArg (fun t => w ≫ t) (agree j i)
    rw [← Category.assoc, ← Category.assoc, hw, hw'] at h
    exact h
  · intro y hy
    exact (hy i a ha).symm

end Q473.Legendre473
