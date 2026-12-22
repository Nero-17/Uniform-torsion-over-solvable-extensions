import Q473Plus.Volume.GenericBasis
import Q473Plus.Volume.MemberKernel

open Module
namespace Q473Plus.Volume

/-- Restriction to the doubled auxiliary divisor tests passage from
the positive twist to the negative twist in every basis coordinate. -/
theorem lowerEmbedding_kernel_of_double_restriction
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] {d : ℕ}
    (b : Basis (Fin d) K L) (lower upper : Submodule ℂ K) (pull : Submodule ℂ L)
    (hl : ∀ j, ∀ f ∈ lower, f • b j ∈ pull)
    (hu : ∀ f ∈ pull, ∀ j, b.equivFun f j ∈ upper)
    {I : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra (R i) K]
    (s : ∀ i, R i) (hs : ∀ i, algebraMap (R i) K (s i) ≠ 0)
    (w : I → K)
    (hmem : ∀ x, (∀ i, ∃ t : R i, w i * x = algebraMap (R i) K (s i * t)) → x ∈ lower)
    (coeff : ∀ i, upper → R i)
    (hcoeff : ∀ i x, algebraMap (R i) K (coeff i x) =
      algebraMap (R i) K (s i) * (w i * x.val))
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (res : upper →ₗ[ℂ] W)
    (ev : ∀ i, W → R i ⧸ Ideal.span {(s i)^2})
    (ev0 : ∀ i, ev i 0 = 0)
    (localRes : ∀ i x, ev i (res x) = Ideal.Quotient.mk _ (coeff i x)) :
    LinearMap.ker (LinearMap.pi fun j : Fin d =>
      res.comp ((LinearMap.proj j).comp (upperEmbedding b upper pull hu))) ≤
      LinearMap.range (lowerEmbedding b lower pull hl) := by
  intro x hx
  have hz := LinearMap.mem_ker.mp hx
  have coord (j : Fin d) : b.equivFun x.val j ∈ lower := by
    apply hmem
    intro i
    let y : upper := upperEmbedding b upper pull hu x j
    have hy : res y = 0 := congrFun hz j
    have hdiv : (s i)^2 ∣ coeff i y := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← localRes, hy, ev0]
    obtain ⟨t, ht⟩ := hdiv
    refine ⟨t, ?_⟩
    change w i * y.val = _
    apply mul_left_cancel₀ (hs i)
    rw [← hcoeff, ht, map_mul, map_pow, map_mul, pow_two, mul_assoc]
  refine ⟨fun j => ⟨b.equivFun x.val j, coord j⟩, ?_⟩
  apply Subtype.ext
  change b.equivFun.symm (b.equivFun x.val) = x.val
  exact b.equivFun.symm_apply_apply _

end Q473Plus.Volume
