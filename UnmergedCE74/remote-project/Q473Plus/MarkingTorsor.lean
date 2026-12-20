import Q473Plus.FibreCoordinates
open Matrix
namespace Q473Plus
variable {I T : Type} [DecidableEq I] [Fintype I] [AddCommGroup T]
local notation "V" => (I → ZMod 3)
local notation "F" => Matrix.GeneralLinearGroup I (ZMod 3)

theorem marking_torsor (e : T ≃+ V) :
    ∃ j : (V ≃+ T) ≃ F, ∀ m x, (j m).val *ᵥ x = e (m x) := by
  have h (m : V ≃+ T) : ∃ b : F, ∀ x, b.val *ᵥ x = e (m x) := by
    let t := m.trans e
    let l : V ≃ₗ[ZMod 3] V :=
      { t with
        map_smul' := by
          intro r v
          change t (r • v) = r • t v
          conv_lhs => rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, map_nsmul]
          rw [← Nat.cast_smul_eq_nsmul (R := ZMod 3), ZMod.natCast_zmod_val] }
    exact Surface.matrix_of_equiv (ZMod 3) l
  choose j hj using h
  have inj : Function.Injective j := by
    intro x y h
    ext v
    apply e.injective
    rw [← hj,← hj,h]
  have sur : Function.Surjective j := by
    intro b
    let m := ((Matrix.GeneralLinearGroup.toLin b).toLinearEquiv.toAddEquiv).trans e.symm
    refine ⟨m,Units.ext (Matrix.ext_of_mulVec_single ?_)⟩
    intro i
    rw [hj]
    exact e.apply_symm_apply _
  exact ⟨Equiv.ofBijective j ⟨inj,sur⟩,hj⟩

theorem equivariant_free_markings {K L : Type} [Field K] [Field L] [Algebra K L]
    (ρ : (L ≃ₐ[K] L) →* F) (e : T ≃+ V)
    (v : F → L) (hv : ∀ s x, v (ρ s * x) = s (v x))
    (free : ∀ u, v u = v 1 → u = 1) :
    ∃ w : (V ≃+ T) → F → L,
      (∀ m u, (∀ x, w m (x*u) = w m x) → u = 1) ∧
      (∀ m m' (u : F), (∀ z, m' z = m (u.val *ᵥ z)) → ∀ x, w m' x = w m (x*u⁻¹)) ∧
      (∀ (s : L ≃ₐ[K] L) m m', (∀ z, e (m' z) = (ρ s).val *ᵥ e (m z)) →
        ∀ x, w m' x = s (w m x)) := by
  obtain ⟨j,hj⟩ := marking_torsor e
  refine ⟨fun m x => v (j m * x⁻¹),?_,?_,?_⟩
  · intro m u h
    have a := h (j m)
    dsimp only at a
    rw [mul_inv_cancel] at a
    have b := mul_inv_eq_one.mp (free _ a)
    exact (mul_left_cancel (b.symm.trans (mul_one _).symm))
  · intro m m' u h x
    have eq : j m' = j m * u := by
      apply Units.ext
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [Units.val_mul,← Matrix.mulVec_mulVec,hj,hj,h]
    dsimp only
    rw [eq,_root_.mul_inv_rev,inv_inv,mul_assoc]
  · intro s m m' h x
    have eq : j m' = ρ s * j m := by
      apply Units.ext
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [Units.val_mul,← Matrix.mulVec_mulVec,hj,hj,h]
    dsimp only
    rw [eq,mul_assoc,hv]
end Q473Plus
