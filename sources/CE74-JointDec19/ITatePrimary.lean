import Mathlib

namespace Q473.ITateProd

def primary (p : ℕ) (M : Type*) [AddCommGroup M] : AddSubgroup M where
  carrier := {x | ∃ n : ℕ, p ^ n • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨n, hy⟩
    refine ⟨m + n, ?_⟩
    rw [smul_add, pow_add, mul_smul _ _ y, hy, smul_zero, add_zero]
    rw [mul_comm, mul_smul, hx, smul_zero]
  neg_mem' := by
    rintro x ⟨n, hx⟩
    exact ⟨n, by rw [smul_neg, hx, neg_zero]⟩

variable {M : Type*} [AddCommGroup M]

theorem killedPrimary {p : ℕ} (x : primary p M) : ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨n, hn⟩ := x.property
  refine ⟨n, ?_⟩
  apply Subtype.ext
  simpa using hn

variable (p : ℕ)

def primaryMap (e : M ≃+ M) (x : primary p M) : primary p M :=
  ⟨e x.val, by
    obtain ⟨n, hn⟩ := x.property
    exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩⟩

def primaryEquiv (e : M ≃+ M) : primary p M ≃+ primary p M where
  toFun := primaryMap p e
  invFun := primaryMap p e.symm
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

variable {G : Type*} [Group G] (ρ : G → (M ≃+ M))

def primaryAction (g : G) : primary p M ≃+ primary p M := primaryEquiv p (ρ g)

theorem primaryOne (one : ∀ v, ρ 1 v = v) (x : primary p M) :
    primaryAction p ρ 1 x = x := Subtype.ext (one x.val)

theorem primaryMul (mul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v))
    (g h : G) (x : primary p M) :
    primaryAction p ρ (g * h) x = primaryAction p ρ g (primaryAction p ρ h x) :=
  Subtype.ext (mul g h x.val)

end Q473.ITateProd
