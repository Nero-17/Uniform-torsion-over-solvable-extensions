import Q473Plus.Effect.CompareLattice
namespace Q473Plus.Effect.RankTables
open Module
variable {R S V : Type} [Ring R] [Ring S] [AddCommGroup V] [Module R V]
    {L : Subring R} (e : S ≃+* ↥L) (Λ : AddSubgroup V)
    (pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ)
def integralAction : S →+* Module.End ℤ Λ where
  toFun s :=
    { toFun x := ⟨(e s).val • x.val,pres (e s) x.val x.property⟩
      map_add' := fun x y => Subtype.ext (smul_add _ x.val y.val)
      map_smul' := fun n x => Subtype.ext (smul_comm (e s).val n x.val) }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (e 1).val • x.val = x.val
    rw [map_one,Subring.coe_one,one_smul]
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (e 0).val • x.val = 0
    rw [map_zero,Subring.coe_zero,zero_smul]
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (e (x+y)).val • v.val = (e x).val • v.val + (e y).val • v.val
    rw [map_add,Subring.coe_add,add_smul]
  map_mul' := by
    intro x y
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (e (x*y)).val • v.val = (e x).val • ((e y).val • v.val)
    rw [map_mul,Subring.coe_mul,mul_smul]
end Q473Plus.Effect.RankTables
