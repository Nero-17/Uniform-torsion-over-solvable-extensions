import Q473TateActual7
import Q473TateActual8
import Q473TateDescent2

namespace Q473Plus.Cad.Fiber7
open Q473.ITateProd Q473Plus.Cad.LevelThree

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

def threePoints : AddSubgroup M where
  carrier := {x | (3 : ℕ) • x = 0}
  zero_mem' := nsmul_zero _
  add_mem' := by
    intro x y hx hy
    change (3 : ℕ) • x = 0 at hx
    change (3 : ℕ) • y = 0 at hy
    exact (smul_add (3 : ℕ) x y).trans (by rw [hx, hy, zero_add])
  neg_mem' := by
    intro x hx
    change (3 : ℕ) • x = 0 at hx
    exact (smul_neg (3 : ℕ) x).trans (by rw [hx, neg_zero])

def reduceTowerThree : tower R 3 M →+ threePoints M where
  toFun x := ⟨x.val 1, (x.property.2 0).trans x.property.1⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem reduceTowerThree_kernel (x : tower R 3 M) :
    reduceTowerThree R M x = 0 ↔ ∃ y : tower R 3 M, x = (3 : ℕ) • y := by
  rw [← tower_kernel_three R x]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem reduceTowerThree_onto
    (div3 : Function.Surjective (fun x : M => (3 : ℕ) • x)) :
    Function.Surjective (reduceTowerThree R M) := by
  intro z
  let a : level 3 M 1 := ⟨z.val, by rw [pow_one]; exact z.property⟩
  obtain ⟨x,hx⟩ := towerOne_surjective R div3 a
  exact ⟨x, Subtype.ext (congrArg Subtype.val hx)⟩

theorem reduceTowerThree_bijective
    (div3 : Function.Surjective (fun x : M => (3 : ℕ) • x)) :
    Function.Bijective (tripleReduction (reduceTowerThree R M)
      (reduceTowerThree_kernel R M)) :=
  tripleBijective _ (reduceTowerThree_kernel R M) (reduceTowerThree_onto R M div3)

end Q473Plus.Cad.Fiber7
