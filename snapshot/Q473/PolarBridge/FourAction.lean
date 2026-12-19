import Q473.PolarBridge.ActualTorsion
import Q473.PolarBridge.Geometry

/-! The action on the fourth Betti lattice uses the same column order
as the chosen coordinates of the finite level module. -/

noncomputable section
namespace Q473.PolarBridge.Betti

variable {E M : Type} [Ring E] [AddCommGroup M] (ρ : E →+* Module.End ℤ M)

private def realizationModule : Module E M where
  smul a x := ρ a x
  one_smul x := DFunLike.congr_fun (map_one ρ) x
  mul_smul a b x := DFunLike.congr_fun (map_mul ρ a b) x
  smul_zero a := map_zero (ρ a)
  smul_add a x y := map_add (ρ a) x y
  add_smul a b x := DFunLike.congr_fun (map_add ρ a b) x
  zero_smul x := DFunLike.congr_fun (map_zero ρ) x

/-- Double the integral representation by the two-column action. -/
def twoAction : Matrix (Fin 2) (Fin 2) E →+* Module.End ℤ (M × M) := by
  letI := realizationModule ρ
  letI := ActualTorsion.twoColumnModule E M
  exact
    { toFun := fun B => (DistribSMul.toAddMonoidHom (M × M) B).toIntLinearMap
      map_zero' := LinearMap.ext fun x => zero_smul (Matrix (Fin 2) (Fin 2) E) x
      map_one' := LinearMap.ext fun x => one_smul (Matrix (Fin 2) (Fin 2) E) x
      map_add' := fun A B => LinearMap.ext fun x => add_smul A B x
      map_mul' := fun A B => LinearMap.ext fun x => mul_smul A B x }

theorem twoAction_apply (B : Matrix (Fin 2) (Fin 2) E) (x : M × M) :
    twoAction ρ B x =
      (ρ (B 0 0) x.1 + ρ (B 0 1) x.2, ρ (B 1 0) x.1 + ρ (B 1 1) x.2) := rfl

theorem twoAction_injective (hρ : Function.Injective ρ) :
    Function.Injective (twoAction ρ) := by
  intro A B h
  apply Matrix.ext
  intro i j
  apply hρ
  apply LinearMap.ext
  intro x
  have h₀ := DFunLike.congr_fun h (x, 0)
  have h₁ := DFunLike.congr_fun h (0, x)
  simp only [twoAction_apply, map_zero, add_zero, zero_add] at h₀ h₁
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst h₀
  · exact congrArg Prod.fst h₁
  · exact congrArg Prod.snd h₀
  · exact congrArg Prod.snd h₁

def fourAction : FourMatrix E →+* Module.End ℤ ((M × M) × (M × M)) :=
  twoAction (twoAction ρ)

theorem fourAction_injective (hρ : Function.Injective ρ) :
    Function.Injective (fourAction ρ) :=
  twoAction_injective (twoAction ρ) (twoAction_injective ρ hρ)

/-- In each row, the two entries of the first block are summed before
adding the contribution of the second block. -/
theorem fourAction_apply (P : FourMatrix E) (x : (M × M) × (M × M)) :
    fourAction ρ P x =
      (((ρ (P 0 0 0 0) x.1.1 + ρ (P 0 0 0 1) x.1.2) +
         (ρ (P 0 1 0 0) x.2.1 + ρ (P 0 1 0 1) x.2.2),
        (ρ (P 0 0 1 0) x.1.1 + ρ (P 0 0 1 1) x.1.2) +
         (ρ (P 0 1 1 0) x.2.1 + ρ (P 0 1 1 1) x.2.2)),
       ((ρ (P 1 0 0 0) x.1.1 + ρ (P 1 0 0 1) x.1.2) +
         (ρ (P 1 1 0 0) x.2.1 + ρ (P 1 1 0 1) x.2.2),
        (ρ (P 1 0 1 0) x.1.1 + ρ (P 1 0 1 1) x.1.2) +
         (ρ (P 1 1 1 0) x.2.1 + ρ (P 1 1 1 1) x.2.2))) := rfl

end Q473.PolarBridge.Betti
