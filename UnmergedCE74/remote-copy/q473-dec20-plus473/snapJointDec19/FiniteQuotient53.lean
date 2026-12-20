import Mathlib

namespace Q473Plus.Cad

variable {V : Type*} [AddCommGroup V] (L : AddSubgroup V)
    (u : V ≃+ V) (hu : ∀ x, u x ∈ L ↔ x ∈ L)

def quotientAut53 (h : ∀ x, u x ∈ L ↔ x ∈ L) : (V ⧸ L) ≃+ (V ⧸ L) where
  toFun := QuotientAddGroup.map L L u.toAddMonoidHom
    (fun {x} hx => (h x).2 hx)
  invFun := QuotientAddGroup.map L L u.symm.toAddMonoidHom
    (fun {x} hx => (h (u.symm x)).1 (by simpa using hx))
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L q
    change QuotientAddGroup.mk' L (u.symm (u x)) = _
    rw [u.symm_apply_apply]
  right_inv := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L q
    change QuotientAddGroup.mk' L (u (u.symm x)) = _
    rw [u.apply_symm_apply]
  map_add' := map_add (QuotientAddGroup.map L L u.toAddMonoidHom
    (fun {x} hx => (h x).2 hx))

theorem quotientAut53_mk (x : V) :
    quotientAut53 L u hu (QuotientAddGroup.mk' L x) =
      QuotientAddGroup.mk' L (u x) := rfl

theorem quotientAut53_equivariant {X : Type*} (s : X → X) (f : X → V)
    (hf : ∀ x, f (s x) = u (f x)) (x : X) :
    QuotientAddGroup.mk' L (f (s x)) =
      quotientAut53 L u hu (QuotientAddGroup.mk' L (f x)) := by
  rw [hf, quotientAut53_mk]

end Q473Plus.Cad
