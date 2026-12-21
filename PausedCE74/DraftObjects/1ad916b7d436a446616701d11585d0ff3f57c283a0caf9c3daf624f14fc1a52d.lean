import Q473TateFiber7

namespace Q473Plus.Cad.Fiber7

variable (p : ℕ) (Γ : Type*) [Group Γ]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [DistribMulAction Γ M] [DistribMulAction Γ N]

/-- Compatible points in the actual kernels of multiplication by p^n,
fixed by the group at every coordinate. -/
abbrev fixedSystem (M : Type*) [AddCommGroup M] [DistribMulAction Γ M] :=
  {x : compatible p M // ∀ (s : Γ) (n : ℕ), s • (x.val n).val = (x.val n).val}

def fixedDescent (e : M ≃+ N) (h : ∀ (s : Γ) (a : M), e (s • a) = s • e a) :
    fixedSystem p Γ M ≃ fixedSystem p Γ N where
  toFun x := ⟨transfer p e x.val, fun s n =>
    (h s (x.val.val n).val).symm.trans (congrArg e (x.property s n))⟩
  invFun y := ⟨transfer p e.symm y.val, by
    intro s n
    change s • e.symm (y.val.val n).val = e.symm (y.val.val n).val
    apply e.injective
    rw [h, e.apply_symm_apply, y.property s n]⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext n
    exact Subtype.ext (e.symm_apply_apply (x.val.val n).val)
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    funext n
    exact Subtype.ext (e.apply_symm_apply (y.val.val n).val)

theorem fixedDescent_tower (R : Type*) [CommRing R] [Module R M] [Module R N]
    (e : M ≃+ N) (h : ∀ (s : Γ) (a : M), e (s • a) = s • e a)
    (x : fixedSystem p Γ M) :
    identify p R (fixedDescent p Γ e h x).val =
      Q473.ITateProd.onTower R p e.toAddMonoidHom (identify p R x.val) :=
  transfer_identify p R e x.val

end Q473Plus.Cad.Fiber7
