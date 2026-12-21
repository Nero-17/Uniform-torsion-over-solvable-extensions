import ITateProd
import ITateModule
import TateGeo30

namespace Q473Plus.Effect.RankTables
open Q473.ITateProd

section Tower
variable (R : Type*) [CommRing R] (p : ℕ) {M N : Type*}
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

def geo31Tower (e : M ≃+ N) : ↥(tower R p M) ≃+ ↥(tower R p N) where
  toFun x := ⟨fun n => e (x.val n),
    (congrArg e x.property.1).trans (map_zero e),
    fun n => (map_nsmul e p (x.val (n + 1))).symm.trans (congrArg e (x.property.2 n))⟩
  invFun y := ⟨fun n => e.symm (y.val n),
    (congrArg e.symm y.property.1).trans (map_zero e.symm),
    fun n => (map_nsmul e.symm p (y.val (n + 1))).symm.trans
      (congrArg e.symm (y.property.2 n))⟩
  left_inv x := Subtype.ext (funext fun n => e.symm_apply_apply (x.val n))
  right_inv y := Subtype.ext (funext fun n => e.apply_symm_apply (y.val n))
  map_add' x y := Subtype.ext (funext fun n => map_add e (x.val n) (y.val n))

theorem geo31Tower_apply (e : M ≃+ N) (x : tower R p M) (n : ℕ) :
    (geo31Tower R p e x).val n = e (x.val n) := rfl

theorem geo31Tower_symm_apply (e : M ≃+ N) (y : tower R p N) (n : ℕ) :
    ((geo31Tower R p e).symm y).val n = e.symm (y.val n) := rfl
end Tower

variable (p : ℕ) [Fact p.Prime] {M N : Type} [AddCommGroup M] [AddCommGroup N]

noncomputable def geo31PrimaryTower (e : M ≃+ N) :
    ↥(tower ℤ_[p] p ↥(primary p M)) ≃+ ↥(tower ℤ_[p] p ↥(primary p N)) :=
  geo31Tower ℤ_[p] p (geo30Primary p e)

theorem geo31PrimaryTower_apply (e : M ≃+ N)
    (x : tower ℤ_[p] p ↥(primary p M)) (n : ℕ) :
    ((geo31PrimaryTower p e x).val n).val = e (x.val n).val := rfl

end Q473Plus.Effect.RankTables


