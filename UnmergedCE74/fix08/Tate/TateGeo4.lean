import TateGeo3

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473Plus.Effect.RankTables Q473.ITateProd Q473.Variety Q473Plus.Cad.LevelThree

variable {M : Type*} [AddCommGroup M]

theorem threeModSmul (n : ℕ) (x : threePoints M) :
    (n % 3) • x = n • x := by
  have kill : (3 : ℕ) • x = 0 := by
    apply Subtype.ext
    exact x.property
  calc
    _ = (n % 3 + n / 3 * 3) • x := by rw [add_smul, mul_smul, kill, smul_zero, add_zero]
    _ = n • x := by rw [Nat.mul_comm (n / 3) 3, Nat.mod_add_div]

def threeModule (M : Type*) [AddCommGroup M] : Module (ZMod 3) (threePoints M) where
  smul a x := a.val • x
  one_smul x := by change (1 : ZMod 3).val • x = x; rw [ZMod.val_one, one_smul]
  mul_smul a b x := by
    change (a * b).val • x = a.val • b.val • x
    rw [ZMod.val_mul, threeModSmul, mul_smul]
  smul_zero a := smul_zero a.val
  smul_add a x y := smul_add a.val x y
  add_smul a b x := by
    change (a + b).val • x = a.val • x + b.val • x
    rw [ZMod.val_add, threeModSmul, add_smul]
  zero_smul x := by change (0 : ZMod 3).val • x = 0; rw [ZMod.val_zero, zero_smul]

def threeMarking {g : ℕ} (e : threePoints M ≃+ Standard g) :
    letI := threeModule M
    Marking g (threePoints M) := by
  letI := threeModule M
  exact { e.symm with
    map_smul' := by
      intro a x
      change e.symm (a • x) = a • e.symm x
      rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact map_nsmul e.symm a.val x }

noncomputable def actualThreeMarking {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation) :=
  threeMarking (threeStandardEquiv A h)

end Q473Plus.Cad.Fiber7


