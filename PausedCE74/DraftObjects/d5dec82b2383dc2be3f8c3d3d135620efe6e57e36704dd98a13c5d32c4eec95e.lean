import Q473TateFiber7
import Q473TateFiber8

namespace Q473Plus.Cad.Descent8
open Q473.ITateProd Q473Plus.Cad.Fiber7

variable (p : ℕ) (R : Type*) [CommRing R]
  {M N A : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
  [Module R M] [Module R N] [Module R A]

/-- Project the product tower and descend along the original fibre marking. -/
def original (e : M ≃+ A) (x : compatible p (Fin 4 → M × N)) :
    compatible p A :=
  transfer p e ((identify p R (M := M)).symm
    (zarhinOut53 R (tower R p M) (tower R p N)
      (zarhinEquiv R p M N (identify p R x))))

theorem original_level (e : M ≃+ A) (x : compatible p (Fin 4 → M × N)) (n : ℕ) :
    ((original p R e x).val n).val = e ((x.val n).val 0).1 := rfl

theorem original_identify (e : M ≃+ A) (x : compatible p (Fin 4 → M × N)) :
    identify p R (original p R e x) =
      onTower R p e.toAddMonoidHom
        (zarhinOut53 R (tower R p M) (tower R p N)
          (zarhinEquiv R p M N (identify p R x))) := by
  unfold original
  rw [transfer_identify, Equiv.apply_symm_apply]

/-- A pointwise intertwiner suffices for the entire compatible system. -/
theorem original_equivariant (e : M ≃+ A)
    (b : (Fin 4 → M × N) ≃+ (Fin 4 → M × N)) (a : A ≃+ A)
    (h : ∀ y, e ((b y 0).1) = a (e (y 0).1))
    (x : compatible p (Fin 4 → M × N)) :
    original p R e (transfer p b x) = transfer p a (original p R e x) := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact h (x.val n).val

end Q473Plus.Cad.Descent8
