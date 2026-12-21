import Mathlib

namespace Q473Plus.Cad

variable {G : Type} [Group G] {A B : Subgroup G}

/-- Left translation on the actual coset fibres of level reduction. -/
def volume_reduction_translate (p : G ⧸ A → G ⧸ B)
    (reduce : ∀ g : G, p (↑g) = ↑g) (g : G) (d : G ⧸ B) :
    {x : G ⧸ A // p x = d} ≃ {x : G ⧸ A // p x = g • d} := by
  have eqv (a : G) (x : G ⧸ A) : p (a • x) = a • p x := by
    induction x using Quotient.inductionOn with
    | _ x =>
      change p (↑(a * x)) = a • p (↑x)
      rw [reduce, reduce]
      rfl
  exact
    { toFun := fun x => ⟨g • x.val, (eqv g x.val).trans (congrArg (g • ·) x.property)⟩
      invFun := fun y => ⟨g⁻¹ • y.val, by rw [eqv, y.property, inv_smul_smul]⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul g x.val)
      right_inv := fun y => Subtype.ext (smul_inv_smul g y.val) }

theorem volume_reduction_equipotent (p : G ⧸ A → G ⧸ B)
    (reduce : ∀ g : G, p (↑g) = ↑g) (d e : G ⧸ B) :
    Nat.card {x : G ⧸ A // p x = d} = Nat.card {x : G ⧸ A // p x = e} := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G d e
  exact Nat.card_congr (volume_reduction_translate p reduce g d)

end Q473Plus.Cad
