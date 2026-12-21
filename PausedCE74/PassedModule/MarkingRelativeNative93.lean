import MarkingCoordinatesNative90
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


def markingRelative93 (p r : V ≃ₗ[ZMod 3] W) : V ≃ₗ[ZMod 3] V := r.trans p.symm

theorem relative_shift93 (p r : V ≃ₗ[ZMod 3] W) (u : V ≃ₗ[ZMod 3] V) :
    u * markingRelative93 (markingRight90 p u) r = markingRelative93 p r := by
  ext x
  exact u.apply_symm_apply (p.symm (r x))

theorem relative_gal93 (p r : V ≃ₗ[ZMod 3] W) (g : W ≃ₗ[ZMod 3] W) :
    markingRelative93 (p.trans g) (r.trans g) = markingRelative93 p r := by
  ext x
  exact congrArg p.symm (g.symm_apply_apply (r x))

def permuteMarking93 (g : W ≃ₗ[ZMod 3] W) :
    (V ≃ₗ[ZMod 3] W) ≃ (V ≃ₗ[ZMod 3] W) where
  toFun r := r.trans g
  invFun r := r.trans g.symm
  left_inv r := by ext x; exact g.symm_apply_apply (r x)
  right_inv r := by ext x; exact g.apply_symm_apply (r x)

#print axioms relative_shift93
#print axioms relative_gal93
end Q473Plus.Lie.Grid.Model
