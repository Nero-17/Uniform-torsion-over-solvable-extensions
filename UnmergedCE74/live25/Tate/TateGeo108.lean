import TateGeo91

namespace Q473Plus.Cad.LevelThree

theorem root_scalar108 {q : ℕ} [NeZero q] (e : ZMod q ≃+ ZMod q) (x : ZMod q) :
    e x = e 1 * x := by
  calc
    e x = e (x.val • (1 : ZMod q)) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    _ = e 1 * x := by rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

noncomputable def root_unit108 {q : ℕ} [NeZero q] (e : ZMod q ≃+ ZMod q) : (ZMod q)ˣ where
  val := e 1
  inv := e.symm 1
  val_inv := (root_scalar108 e (e.symm 1)).symm.trans (e.apply_symm_apply 1)
  inv_val := (root_scalar108 e.symm (e 1)).symm.trans (e.symm_apply_apply 1)

variable {L : Type} [Field L] {p : ℕ} [Fact p.Prime]
    (old new : ∀ n : ℕ, ZMod (p^n) ≃+ Additive (rootsOfUnity (p^n) L))

theorem root_change108 (n : ℕ) (z : Additive (rootsOfUnity (p^n) L)) :
    (new n).symm z =
      (root_unit108 ((old n).trans (new n).symm)).val * (old n).symm z := by
  obtain ⟨x, rfl⟩ := (old n).surjective z
  rw [AddEquiv.symm_apply_apply]
  exact root_scalar108 ((old n).trans (new n).symm) x

theorem root_units_compatible108
    (ho : ∀ n, rootDown91 p n (old (n+1) 1) = old n 1)
    (hn : ∀ n, rootDown91 p n (new (n+1) 1) = new n 1) (n : ℕ) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))
      (root_unit108 ((old (n+1)).trans (new (n+1)).symm)).val =
        (root_unit108 ((old n).trans (new n).symm)).val := by
  have h := rootCoordinates91 p n (new (n+1)) (new n) (hn n) (old (n+1) 1)
  rw [ho n] at h
  exact h.symm

end Q473Plus.Cad.LevelThree
