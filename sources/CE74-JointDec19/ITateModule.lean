import ITatePrimary
import ITateResidue

namespace Q473.ITateProd

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]

noncomputable def primaryScalar (a : ℤ_[p]) (x : primary p M) : primary p M :=
  (PadicInt.toZModPow (Classical.choose (killedPrimary x)) a).val • x

theorem primaryScalar_eq (a : ℤ_[p]) {x : primary p M} {n : ℕ}
    (hx : p^n • x = 0) :
    primaryScalar a x = (PadicInt.toZModPow n a).val • x := by
  let m := Classical.choose (killedPrimary x)
  have hm : p^m • x = 0 := Classical.choose_spec (killedPrimary x)
  unfold primaryScalar
  trans (PadicInt.toZModPow (max m n) a).val • x
  · apply residue_smul hm
    exact (reduce_val (le_refl m) a).trans (reduce_val (le_max_left m n) a).symm
  · apply residue_smul hx
    exact (reduce_val (le_max_right m n) a).trans (reduce_val (le_refl n) a).symm

theorem primaryKilledAbove {x : primary p M} {n m : ℕ} (hx : p^n • x = 0)
    (h : n ≤ m) : p^m • x = 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk, pow_add, mul_comm, mul_smul, hx, smul_zero]

noncomputable instance primaryModule : Module ℤ_[p] (primary p M) where
  smul := primaryScalar
  one_smul x := by
    obtain ⟨n,hx⟩ := killedPrimary x
    change primaryScalar (1 : ℤ_[p]) x = x
    rw [primaryScalar_eq _ hx]
    exact (residue_smul hx (a := (PadicInt.toZModPow n (1 : ℤ_[p])).val) (b := 1)
      (by rw [reduce_val (le_refl n), map_one, Nat.cast_one])).trans (one_smul ℕ x)
  mul_smul a b x := by
    obtain ⟨n,hx⟩ := killedPrimary x
    change primaryScalar (a*b) x = primaryScalar a (primaryScalar b x)
    have hb : p^n • primaryScalar b x = 0 := by
      rw [primaryScalar_eq _ hx, smul_comm, hx, smul_zero]
    rw [primaryScalar_eq _ hx, primaryScalar_eq a hb, primaryScalar_eq b hx, ← mul_smul]
    apply residue_smul hx
    rw [Nat.cast_mul, reduce_val (le_refl n), reduce_val (le_refl n),
      reduce_val (le_refl n), map_mul]
  smul_zero a := by
    change primaryScalar a (0 : primary p M) = 0
    unfold primaryScalar
    exact smul_zero _
  smul_add a x y := by
    obtain ⟨n,hx⟩ := killedPrimary x
    obtain ⟨m,hy⟩ := killedPrimary y
    have h1 := primaryKilledAbove hx (le_max_left n m)
    have h2 := primaryKilledAbove hy (le_max_right n m)
    have h3 : p^(max n m) • (x+y) = 0 := by rw [smul_add, h1, h2, zero_add]
    change primaryScalar a (x+y) = primaryScalar a x + primaryScalar a y
    rw [primaryScalar_eq _ h3, primaryScalar_eq _ h1, primaryScalar_eq _ h2, smul_add]
  add_smul a b x := by
    obtain ⟨n,hx⟩ := killedPrimary x
    change primaryScalar (a+b) x = primaryScalar a x + primaryScalar b x
    rw [primaryScalar_eq _ hx, primaryScalar_eq _ hx, primaryScalar_eq _ hx, ← add_smul]
    apply residue_smul hx
    rw [Nat.cast_add, reduce_val (le_refl n), reduce_val (le_refl n),
      reduce_val (le_refl n), map_add]
  zero_smul x := by
    obtain ⟨n,hx⟩ := killedPrimary x
    change primaryScalar (0 : ℤ_[p]) x = 0
    rw [primaryScalar_eq _ hx, map_zero, ZMod.val_zero, zero_smul]

end Q473.ITateProd
