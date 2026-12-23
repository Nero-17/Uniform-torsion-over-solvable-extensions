import Mathlib

namespace Q473.Blocks782
abbrev V (K : Type*) := K × K × K × K
variable {K : Type*} [Field K]

def B (v x : V K) : K :=
  v.1*x.2.2.1 + v.2.1*x.2.2.2 - v.2.2.1*x.1 - v.2.2.2*x.2.1

def symp (K : Type*) [Field K] : Subgroup (Equiv.Perm (V K)) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro f g hf hg x y
    exact (hf (g x) (g y)).trans (hg x y)
  inv_mem' := by
    intro g hg x y
    change B (g.symm x) (g.symm y) = B x y
    simpa using (hg (g.symm x) (g.symm y)).symm

def inclusion : symp K →* Equiv.Perm (V K) := (symp K).subtype

theorem faithful : Function.Injective (inclusion (K := K)) :=
  fun _ _ h => Subtype.ext h

def shearByMap (a : K) (x : V K) : V K := (x.1 + a*x.2.1, x.2.1, x.2.2.1, x.2.2.2 - a*x.2.2.1)

theorem shearBy_preserves (a : K) (x y : V K) :
    B (shearByMap a x) (shearByMap a y) = B x y := by
  simp only [B, shearByMap]
  ring

def shearBy (a : K) : symp K :=
  ⟨{ toFun := shearByMap a
     invFun := shearByMap (-a)
     left_inv := by intro x; ext <;> simp [shearByMap] <;> ring
     right_inv := by intro x; ext <;> simp [shearByMap] <;> ring },
    shearBy_preserves a⟩

theorem shearBy_inv (a : K) : (shearBy a)⁻¹ = shearBy (-a) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rfl

def upperMap (a : K) (x : V K) : V K := (x.1 + a*x.2.2.2, x.2.1 + a*x.2.2.1, x.2.2.1, x.2.2.2)

theorem upper_preserves (a : K) (x y : V K) :
    B (upperMap a x) (upperMap a y) = B x y := by
  simp only [B, upperMap]
  ring

def upper (a : K) : symp K :=
  ⟨{ toFun := upperMap a
     invFun := upperMap (-a)
     left_inv := by intro x; ext <;> simp [upperMap] <;> ring
     right_inv := by intro x; ext <;> simp [upperMap] <;> ring },
    upper_preserves a⟩

theorem upper_inv (a : K) : (upper a)⁻¹ = upper (-a) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rfl

def rootMap (a : K) (x : V K) : V K := (x.1 + a*x.2.2.1, x.2.1, x.2.2.1, x.2.2.2)

theorem root_preserves (a : K) (x y : V K) :
    B (rootMap a x) (rootMap a y) = B x y := by
  simp only [B, rootMap]
  ring

def root (a : K) : symp K :=
  ⟨{ toFun := rootMap a
     invFun := rootMap (-a)
     left_inv := by intro x; ext <;> simp [rootMap] <;> ring
     right_inv := by intro x; ext <;> simp [rootMap] <;> ring },
    root_preserves a⟩

theorem root_inv (a : K) : (root a)⁻¹ = root (-a) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rfl

def shear : symp K := shearBy (1 : K)

theorem shear_apply (x : V K) : inclusion shear x =
    (x.1 + x.2.1, x.2.1, x.2.2.1, x.2.2.2 - x.2.2.1) := by
  change shearByMap 1 x = _
  simp [shearByMap]

theorem shear_inv : (shear (K := K))⁻¹ = shearBy (-1 : K) :=
  shearBy_inv 1

end Q473.Blocks782

