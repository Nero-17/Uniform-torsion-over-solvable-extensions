import TateGeo92
import TateGeo128
namespace Q473Plus.Cad.LevelThree
variable {K E : Type} [Field K] [Field E] (f : K ≃+* E) (p n : ℕ)

theorem restriction52A8 (σ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (x : Additive (rootsOfUnity (p^n) (AlgebraicClosure K))) :
    rootAction128 (((closure19 f).symm.trans σ).trans (closure19 f)) p n
      (rootChange92 f p n x) = rootChange92 f p n (rootAction128 σ p n x) := by
  apply congrArg Additive.ofMul
  apply Subtype.ext
  apply Units.ext
  change closure19 f (σ ((closure19 f).symm (closure19 f x.toMul.val.val))) =
    closure19 f (σ x.toMul.val.val)
  rw [RingEquiv.symm_apply_apply]

theorem exponent52A8 (σ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (e : ZMod (p^n) ≃+ Additive (rootsOfUnity (p^n) (AlgebraicClosure K))) :
    (e.trans (rootChange92 f p n)).symm
      (rootAction128 (((closure19 f).symm.trans σ).trans (closure19 f)) p n
        (rootChange92 f p n (e 1))) = e.symm (rootAction128 σ p n (e 1)) := by
  rw [restriction52A8 f p n σ]
  exact congrArg e.symm ((rootChange92 f p n).symm_apply_apply _)
end Q473Plus.Cad.LevelThree
