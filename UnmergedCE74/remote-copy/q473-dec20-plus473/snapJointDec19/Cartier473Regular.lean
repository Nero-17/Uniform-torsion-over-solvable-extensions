import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Cartier473

set_option backward.isDefEq.respectTransparency.types false

theorem germ_mul_injective_of_dense_units (X : Scheme.{0}) [IsReduced X]
    (U : X.Opens) (s : Γ(X, U)) (D : Set X) (hd : Dense D)
    (hu : ∀ y : X, y ∈ D → ∀ hy : y ∈ U, IsUnit (X.presheaf.germ U y hy s))
    (x : X) (hx : x ∈ U) :
    Function.Injective (fun t => X.presheaf.germ U x hx s * t) := by
  intro a b hab
  apply sub_eq_zero.mp
  have h : X.presheaf.germ U x hx s * (a - b) = 0 :=
    (mul_sub _ _ _).trans (sub_eq_zero.mpr hab)
  obtain ⟨V, hxV, t, ht⟩ := X.presheaf.exists_germ_eq (a - b)
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  have hx' : x ∈ U ⊓ V := ⟨hx, hxV⟩
  have hz : X.presheaf.germ (U ⊓ V) x hx'
      (X.presheaf.map i.op s * X.presheaf.map j.op t) =
      X.presheaf.germ (U ⊓ V) x hx' 0 := by
    rw [map_mul, map_zero, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, ht]
    exact h
  obtain ⟨W, hxW, k, l, he⟩ := X.presheaf.germ_eq x hx' hx' _ _ hz
  rw [map_mul, map_zero] at he
  have htW : X.presheaf.map k.op (X.presheaf.map j.op t) = 0 := by
    apply eq_zero_of_basicOpen_eq_bot
    apply le_bot_iff.mp
    intro z hz
    obtain ⟨y, hy, hyD⟩ := hd.inter_open_nonempty
      (X.basicOpen (X.presheaf.map k.op (X.presheaf.map j.op t)))
      (X.basicOpen _).isOpen ⟨z, hz⟩
    obtain ⟨hyW, hut⟩ := (X.mem_basicOpen'' _ y).mp hy
    have hus : IsUnit (X.presheaf.germ W y hyW
        (X.presheaf.map k.op (X.presheaf.map i.op s))) := by
      rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
      exact hu y hyD _
    exfalso
    apply (hus.mul hut).ne_zero
    rw [← map_mul, he, map_zero]
  rw [← ht, ← X.presheaf.germ_res_apply j x hx' t,
    ← X.presheaf.germ_res_apply k x hxW, htW, map_zero]

end Cartier473
