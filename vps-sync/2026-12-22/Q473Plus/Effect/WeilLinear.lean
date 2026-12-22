import Mathlib.Algebra.Module.ZMod
noncomputable section
namespace Q473Plus.Effect.RankTables
variable {N : ℕ} [NeZero N] {M W : Type} [AddCommGroup M] [Module (ZMod N) M]
    [AddCommGroup W] (pairing : M →+ M →+ W) (l : W ≃+ ZMod N)

def weilLinear : M →ₗ[ZMod N] M →ₗ[ZMod N] ZMod N :=
  AddMonoidHom.toZModLinearMap N
    { toFun := fun x => (l.toAddMonoidHom.comp (pairing x)).toZModLinearMap N
      map_zero' := by
        apply LinearMap.ext
        intro y
        change l (pairing 0 y) = 0
        simp
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro y
        change l (pairing (x+z) y) = l (pairing x y) + l (pairing z y)
        simp }

@[simp] theorem weilLinear_apply (x y : M) :
    weilLinear pairing l x y = l (pairing x y) := rfl

theorem weilLinear_nd (perfect : ∀ y z, (∀ x, pairing x y = pairing x z) → y = z)
    (y : M) (hy : ∀ x, weilLinear pairing l x y = 0) : y = 0 := by
  apply perfect
  intro x
  apply l.injective
  rw [map_zero,map_zero]
  exact hy x
end Q473Plus.Effect.RankTables
end
