import Mathlib

/-! Conjugating a polarized isomorphism and restricting to an intersection lattice. -/

namespace Q473.Polar

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The lattice in the short rational space before multiplication by p. -/
def transportedIntersection (L : AddSubgroup V) (S : Submodule ℚ V)
    (T : V ≃ₗ[ℚ] V) : AddSubgroup V :=
  (L.comap T.symm.toLinearMap.toAddMonoidHom) ⊓ S.toAddSubgroup

theorem transportedIntersection_mem (L : AddSubgroup V) (S : Submodule ℚ V)
    (T : V ≃ₗ[ℚ] V) (x : V) :
    x ∈ transportedIntersection L S T ↔ T.symm x ∈ L ∧ x ∈ S := Iff.rfl

/-- The direction is from the p-polarization to the q-polarization. -/
noncomputable def transportedIsom (T R f : V ≃ₗ[ℚ] V) : V ≃ₗ[ℚ] V :=
  (T.symm.trans f).trans R

theorem transportedIsom_apply (T R f : V ≃ₗ[ℚ] V) (x : V) :
    transportedIsom T R f x = R (f (T.symm x)) := rfl

theorem transportedIsom_isometry (T R f : V ≃ₗ[ℚ] V) (Q : V → ℝ)
    (hpull : ∀ x, Q (R (f x)) = Q (T x)) (x : V) :
    Q (transportedIsom T R f x) = Q x := by
  rw [transportedIsom_apply, hpull, LinearEquiv.apply_symm_apply]

theorem transportedIsom_integral (L : AddSubgroup V) (T R f : V ≃ₗ[ℚ] V)
    {p q : ℕ} (hT : ∀ x ∈ L, p • T.symm x ∈ L) (hR : ∀ x ∈ L, q • R x ∈ L)
    (hf : ∀ x ∈ L, f x ∈ L) (x : V) (hx : x ∈ L) :
    (p * q) • transportedIsom T R f x ∈ L := by
  have hy := hR _ (hf _ (hT x hx))
  rw [map_nsmul, map_nsmul, ← mul_smul, Nat.mul_comm q] at hy
  exact hy

theorem transportedIsom_mem (L : AddSubgroup V) (S : Submodule ℚ V)
    (T R f : V ≃ₗ[ℚ] V) (hf : ∀ x, f x ∈ L ↔ x ∈ L)
    (hS : S.map (transportedIsom T R f).toLinearMap = S) (x : V) :
    transportedIsom T R f x ∈ transportedIntersection L S R ↔
      x ∈ transportedIntersection L S T := by
  have hsub : transportedIsom T R f x ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      rw [← hS] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      have : y = x := (transportedIsom T R f).injective hxy
      exact this ▸ hy
    · intro hx
      rw [← hS]
      exact ⟨x, hx, rfl⟩
  rw [transportedIntersection_mem, transportedIntersection_mem, hsub,
    transportedIsom_apply, LinearEquiv.symm_apply_apply, hf]

noncomputable def transportedIntersectionEquiv (L : AddSubgroup V) (S : Submodule ℚ V)
    (T R f : V ≃ₗ[ℚ] V) (hf : ∀ x, f x ∈ L ↔ x ∈ L)
    (hS : S.map (transportedIsom T R f).toLinearMap = S) :
    transportedIntersection L S T ≃+ transportedIntersection L S R where
  toFun x := ⟨transportedIsom T R f x.val,
    (transportedIsom_mem L S T R f hf hS x.val).mpr x.property⟩
  invFun y := ⟨(transportedIsom T R f).symm y.val, by
    apply (transportedIsom_mem L S T R f hf hS _).mp
    rw [LinearEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext ((transportedIsom T R f).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((transportedIsom T R f).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (transportedIsom T R f) x.val y.val)

end Q473.Polar
