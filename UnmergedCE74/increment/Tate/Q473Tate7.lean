import ITateProd

namespace Q473Plus.Cad.Tate7
open Q473.ITateProd

variable (R : Type*) [CommRing R] (p : ℕ)
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- Transport a compatible sequence along the descent isomorphism of point groups. -/
def descend (e : M ≃+ N) : tower R p M ≃+ tower R p N where
  toFun := onTower R p e.toAddMonoidHom
  invFun := onTower R p e.symm.toAddMonoidHom
  left_inv x := by
    apply Subtype.ext
    funext n
    exact e.symm_apply_apply (x.val n)
  right_inv x := by
    apply Subtype.ext
    funext n
    exact e.apply_symm_apply (x.val n)
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add e (x.val n) (y.val n)

@[simp] theorem descend_level (e : M ≃+ N) (x : tower R p M) (n : ℕ) :
    (descend R p e x).val n = e (x.val n) := rfl

theorem descend_intertwines (e : M ≃+ N) (f : M →+ M) (g : N →+ N)
    (h : ∀ a, e (f a) = g (e a)) (x : tower R p M) :
    descend R p e (onTower R p f x) = onTower R p g (descend R p e x) := by
  apply Subtype.ext
  funext n
  exact h (x.val n)

theorem descend_fixed_iff (e : M ≃+ N) (f : M →+ M) (g : N →+ N)
    (h : ∀ a, e (f a) = g (e a)) (x : tower R p M) :
    onTower R p g (descend R p e x) = descend R p e x ↔ onTower R p f x = x := by
  rw [← descend_intertwines R p e f g h x]
  exact (descend R p e).injective.eq_iff

end Q473Plus.Cad.Tate7
