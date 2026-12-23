import Mathlib

namespace Q473.Integral3011
open scoped commutatorElement
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type*} [AddCommGroup M] [DistribMulAction G M]

def derived (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n+1 => (⁅derived H n, derived H n⁆ : Subgroup G).topologicalClosure

theorem transport (g : G) (H : Subgroup G) (n : ℕ) :
    derived (H.map (MulAut.conj g).toMonoidHom) n =
      (derived H n).map (MulAut.conj g).toMonoidHom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [derived, derived, ih, ← Subgroup.map_commutator]
    let e : G ≃ₜ G := { (MulAut.conj g).toEquiv with
      continuous_toFun := by change Continuous (fun x : G => g * x * g⁻¹); fun_prop
      continuous_invFun := by change Continuous (fun x : G => g⁻¹ * x * g); fun_prop }
    apply SetLike.coe_injective
    exact (e.image_closure (↑(⁅derived H n, derived H n⁆ : Subgroup G) : Set G)).symm

def fixed (M : Type*) [AddCommGroup M] [DistribMulAction G M]
    (H : Subgroup G) : AddSubgroup M where
  carrier := {x | ∀ h ∈ H, h • x = x}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' := by
    intro x y hx hy h hh
    rw [smul_add, hx h hh, hy h hh]
  neg_mem' := by
    intro x hx h hh
    rw [smul_neg, hx h hh]

variable (g : G) (H : Subgroup G)

def towerIso (n : ℕ) : fixed M (derived H n) ≃+
    fixed M (derived (H.map (MulAut.conj g).toMonoidHom) n) where
  toFun x := ⟨g • x.val, by
    intro y hy
    rw [transport] at hy
    obtain ⟨h,hh,rfl⟩ := hy
    change (g * h * g⁻¹) • (g • x.val) = _
    rw [mul_smul, inv_smul_smul, mul_smul, x.property h hh]⟩
  invFun x := ⟨g⁻¹ • x.val, by
    intro h hh
    have eq := x.property ((MulAut.conj g).toMonoidHom h)
      (by rw [transport]; exact ⟨h,hh,rfl⟩)
    change (g * h * g⁻¹) • x.val = x.val at eq
    rw [mul_smul, mul_smul] at eq
    exact (inv_smul_smul g (h • (g⁻¹ • x.val))).symm.trans (congrArg (fun z : M => g⁻¹ • z) eq)⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.val)
  right_inv x := Subtype.ext (smul_inv_smul g x.val)
  map_add' x y := Subtype.ext (smul_add g x.val y.val)

theorem compatible (m n : ℕ) (x : fixed M (derived H m)) (y : fixed M (derived H n))
    (h : x.val = y.val) :
    (towerIso g H m x).val = (towerIso g H n y).val :=
  congrArg (fun z : M => g • z) h

end Q473.Integral3011
#print axioms Q473.Integral3011.compatible
#print axioms Q473.Integral3011.towerIso
