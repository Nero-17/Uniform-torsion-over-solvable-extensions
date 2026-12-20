import ITateProd

namespace Q473.ITateProd

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

theorem killedLevel (x : tower ℤ_[p] p M) (n : ℕ) :
    (p : ℤ_[p]) ^ n • x.val n = 0 := by
  induction n with
  | zero => rw [pow_zero, one_smul, x.property.1]
  | succ n ih => rw [pow_succ, mul_smul, Nat.cast_smul_eq_nsmul, x.property.2 n, ih]

theorem scalarLevel (a : ℤ_[p]) (x : tower ℤ_[p] p M) (n : ℕ) :
    a • x.val n = (PadicInt.toZModPow n a).val • x.val n := by
  let k := (PadicInt.toZModPow n a).val
  have hd : (p : ℤ_[p]) ^ n ∣ a - (k : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  change a • x.val n = k • x.val n
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
  obtain ⟨b,hb⟩ := hd
  rw [hb, mul_comm, mul_smul, killedLevel, smul_zero]

variable {G : Type*} [Group G] (ρ : G → (M ≃+ M))

noncomputable def padicAction (g : G) : tower ℤ_[p] p M ≃ₗ[ℤ_[p]] tower ℤ_[p] p M where
  toFun := onTower ℤ_[p] p (ρ g).toAddMonoidHom
  invFun := onTower ℤ_[p] p (ρ g).symm.toAddMonoidHom
  left_inv x := Subtype.ext (funext fun n => (ρ g).symm_apply_apply (x.val n))
  right_inv x := Subtype.ext (funext fun n => (ρ g).apply_symm_apply (x.val n))
  map_add' x y := Subtype.ext (funext fun n => map_add (ρ g) (x.val n) (y.val n))
  map_smul' a x := by
    apply Subtype.ext
    funext n
    let y : tower ℤ_[p] p M := onTower ℤ_[p] p (ρ g).toAddMonoidHom x
    change ρ g (a • x.val n) = a • y.val n
    rw [scalarLevel a x, scalarLevel a y, map_nsmul]
    rfl

noncomputable def padicRep (one : ∀ v, ρ 1 v = v)
    (mul : ∀ g h v, ρ (g*h) v = ρ g (ρ h v)) :
    G →* (tower ℤ_[p] p M ≃ₗ[ℤ_[p]] tower ℤ_[p] p M) where
  toFun := padicAction ρ
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    funext n
    exact one (x.val n)
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    funext n
    exact mul g h (x.val n)

end Q473.ITateProd
