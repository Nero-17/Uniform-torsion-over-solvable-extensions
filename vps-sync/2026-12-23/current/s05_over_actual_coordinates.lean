import s05_over_conditional

namespace Q473.Over1506

open Matrix

variable {n : ℕ} {E V : Type*} [AddCommGroup E] [AddCommGroup V] [Module ℚ V]

def rationalVec (z : Fin n → ℤ) : Fin n → ℚ := fun i => (z i : ℚ)

theorem signed_coordinates (b : Module.Basis (Fin n) ℤ E) (v : Fin n → E)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : M = b.toMatrix v)
    (ι : E →+ V) (a : Module.Basis (Fin n) ℚ V) (ha : ∀ i, a i = ι (v i))
    (e : E) :
    (M.det : ℚ) • a.equivFun (ι e) =
      rationalVec (M.adjugate.mulVec (b.equivFun e)) := by
  let z := M.adjugate.mulVec (b.equivFun e)
  have hz : M.mulVec z = M.det • b.equivFun e := numerator_identity M _
  have he : (∑ i, z i • v i) = M.det • e := by
    apply b.equivFun.injective
    rw [map_smul, ← hz, map_sum]
    funext j
    rw [Finset.sum_apply]
    change (∑ i, b.equivFun (z i • v i) j) = ∑ i, M j i * z i
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, hM]
    rfl
  have hι := congrArg ι he
  rw [map_sum, map_zsmul] at hι
  apply a.equivFun.symm.injective
  rw [map_smul, LinearEquiv.symm_apply_apply, a.equivFun_symm_apply,
    Int.cast_smul_eq_zsmul, ← hι]
  apply Finset.sum_congr rfl
  intro i _
  change ι (z i • v i) = (z i : ℚ) • a i
  rw [map_zsmul, Int.cast_smul_eq_zsmul, ha]

theorem signed_image (b : Module.Basis (Fin n) ℤ E) (v : Fin n → E)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : M = b.toMatrix v)
    (ι : E →+ V) (a : Module.Basis (Fin n) ℚ V) (ha : ∀ i, a i = ι (v i)) :
    Set.range (fun e => (M.det : ℚ) • a.equivFun (ι e)) =
      rationalVec '' (numerators M : Set (Fin n → ℤ)) := by
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨_, ⟨b.equivFun e, rfl⟩, (signed_coordinates b v M hM ι a ha e).symm⟩
  · rintro ⟨z, ⟨y, hy⟩, rfl⟩
    change M.adjugate.mulVec y = z at hy
    obtain ⟨e, rfl⟩ := b.equivFun.surjective y
    exact ⟨e, (signed_coordinates b v M hM ι a ha e).trans (congrArg rationalVec hy)⟩

-- Only the modulus uses the absolute value. Cancellation uses the signed
-- determinant in ℚ and needs no positivity assumption.
theorem actual_coordinates (b : Module.Basis (Fin n) ℤ E) (v : Fin n → E)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : M = b.toMatrix v) (hd : M.det ≠ 0)
    (ι : E →+ V) (a : Module.Basis (Fin n) ℚ V) (ha : ∀ i, a i = ι (v i))
    (x : Fin n → ℚ) :
    x ∈ Set.range (fun e => a.equivFun (ι e)) ↔
      ∃ z : Fin n → ℤ,
        z ∈ ((numerators M).map (reduceVec M.det.natAbs)).comap (reduceVec M.det.natAbs) ∧
        rationalVec z = (M.det : ℚ) • x := by
  rw [recovery M]
  change _ ↔ (M.det : ℚ) • x ∈ rationalVec '' (numerators M : Set (Fin n → ℤ))
  rw [← signed_image b v M hM ι a ha]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, rfl⟩
  · rintro ⟨e, he⟩
    have hq : (M.det : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨e, ?_⟩
    funext i
    exact mul_left_cancel₀ hq (congrFun he i)

end Q473.Over1506
