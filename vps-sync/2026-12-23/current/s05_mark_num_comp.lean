import Mathlib

noncomputable section
namespace Q473.Mark.NumComp

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Λ : AddSubgroup V) (p N : ℕ) (T : V ≃ₗ[ℚ] V)

def numerator : V →+ V where
  toFun v := p • T v
  map_zero' := by rw [map_zero, smul_zero]
  map_add' x y := by rw [map_add, smul_add]

variable (h : ∀ v ∈ Λ, p • T v ∈ Λ)
    (g : ∀ v ∈ Λ, p • T.symm v ∈ Λ)

def descend (a : ∀ v ∈ Λ, p • T v ∈ Λ) : V ⧸ Λ →+ V ⧸ Λ :=
  QuotientAddGroup.map Λ Λ (numerator p T) (fun v hv => a v hv)

theorem representative (v : V) :
    descend Λ p T h (QuotientAddGroup.mk' Λ v) =
      QuotientAddGroup.mk' Λ (p • T v) := rfl

theorem quotient_ab (x : V ⧸ Λ) :
    descend Λ p T h (descend Λ p T.symm g x) = p • (p • x) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective Λ x
  rw [representative, representative, map_nsmul T, T.apply_symm_apply,
    map_nsmul, map_nsmul]

def times (A : Type*) [AddCommGroup A] (n : ℕ) : A →+ A where
  toFun a := n • a
  map_zero' := smul_zero n
  map_add' a b := smul_add n a b

abbrev level := (times (V ⧸ Λ) N).ker

def action (a : ∀ v ∈ Λ, p • T v ∈ Λ) : level Λ N →+ level Λ N where
  toFun x := ⟨descend Λ p T a x.val, by
    change N • descend Λ p T a x.val = 0
    have hx : N • x.val = 0 := x.property
    rw [← map_nsmul, hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (descend Λ p T a))
  map_add' x y := Subtype.ext (map_add (descend Λ p T a) x.val y.val)

theorem ab (x : level Λ N) :
    action Λ p N T h (action Λ p N T.symm g x) = p • (p • x) := by
  apply Subtype.ext
  exact quotient_ab Λ p T h g x.val

theorem ba (x : level Λ N) :
    action Λ p N T.symm g (action Λ p N T h x) = p • (p • x) := by
  exact ab Λ p N T.symm g h x

end Q473.Mark.NumComp
