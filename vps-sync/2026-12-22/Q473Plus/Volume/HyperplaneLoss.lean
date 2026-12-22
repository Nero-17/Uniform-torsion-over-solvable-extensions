import Q473Plus.Volume.MemberKernel
import Q473Plus.Volume.Avoidance

open Module
namespace Q473Plus.Volume

/-- In rational frames on the components of a reduced hyperplane,
choose a single multiplier nonzero at every generic point.  No injective
comparison map on sections is assumed. -/
theorem hyperplane_loss
    {K W H U : Type} [AddCommGroup K] [Module ℂ K]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup U] [Module ℂ U]
    {I : Type} {R : I → Type} [∀ i, CommRing (R i)]
    (a : ∀ i, R i) (A B : Submodule ℂ K) (h : A ≤ B)
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (coeff : ∀ i, B → R i)
    (lower : ∀ x : B, (∀ i, a i ∣ coeff i x) → x.val ∈ A)
    (res : B →ₗ[ℂ] W)
    (ev : ∀ i, W → R i ⧸ Ideal.span {a i})
    (evZero : ∀ i, ev i 0 = 0)
    (localRes : ∀ x i, ev i (res x) = Ideal.Quotient.mk _ (coeff i x))
    {J : Type} [Finite J] {F : J → Type} [∀ j, Field (F j)] [∀ j, Algebra ℂ (F j)]
    (eval : ∀ j, U →ₗ[ℂ] F j) (generated : ∀ j, ∃ u, eval j u ≠ 0)
    (source : ∀ j, W → F j) (target : ∀ j, H → F j)
    (detect : ∀ x y, (∀ j, source j x = source j y) → x = y)
    (multiply : U → W →ₗ[ℂ] H)
    (frames : ∀ u x j, target j (multiply u x) = eval j u * source j x) :
    (∃ M : MemberRestriction A B, finrank ℂ M.Ample = finrank ℂ H) ∧
    finrank ℂ A ≤ finrank ℂ B ∧ finrank ℂ B ≤ finrank ℂ A + finrank ℂ H := by
  obtain ⟨u, hu⟩ := avoid_associated_points eval generated
  have inj : Function.Injective (multiply u) := by
    intro x y eq
    apply detect
    intro j
    apply mul_left_cancel₀ (hu j)
    rw [← frames, ← frames, eq]
  let M := MemberRestriction.ofLocalQuotients a A B h coeff lower res
    (multiply u) inj ev evZero localRes
  refine ⟨⟨M, rfl⟩, ?_⟩
  have bound := fixed_member_rank M.multiply M.restrict M.regular M.exactness
  exact ⟨bound.1, bound.2.trans (Nat.add_le_add_left
    (LinearMap.finrank_le_finrank_of_injective inj) _)⟩

end Q473Plus.Volume

