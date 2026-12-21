import MarkingMomentDetectNative93
import MarkingWeightedNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

noncomputable def markingMoments93
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω)) :=
  markingWeighted93 (fun r (i : List (V ≃ₗ[ZMod 3] V)) => (i.map (a r).val).prod)

theorem marking_moment_recover93
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    (p q : V ≃ₗ[ZMod 3] W) (v w : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (eq : markingMoments93 a p v = markingMoments93 a q w) (r : V ≃ₗ[ZMod 3] W) :
    v.val (markingRelative93 p r) = w.val (markingRelative93 q r) := by
  have inj : Function.Injective (fun t => (a t).val) := by
    intro t s h
    let u := markingRelative93 t s
    have hs : markingRight90 t u = s := by
      ext x
      exact t.apply_symm_apply (s x)
    have hu : u = 1 := by
      apply (a t).property
      intro x
      change (shiftFree91 (a t) u).val x = (a t).val x
      rw [← shift,hs]
      exact (congrFun h x).symm
    rw [hu] at hs
    exact (marking_right_laws90 t 1 1).1.symm.trans hs
  apply sub_eq_zero.mp
  refine moment_detect93 (fun t => (a t).val) inj
    (fun t => v.val (markingRelative93 p t) - w.val (markingRelative93 q t)) ?_ r
  intro i
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun eq i)

#print axioms marking_moment_recover93
end Q473Plus.Lie.Grid.Model
