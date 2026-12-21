import Mathlib

namespace Q473Plus.K03

/-- Apply the quotient property of multiplication by l to the difference
between an endomorphism and its scalar representative on l-torsion. -/
theorem scalar_mod_factor {A : Type*} [AddCommGroup A] (l : ℕ)
    (quotient : ∀ g : A →+ A, (∀ x, l • x = 0 → g x = 0) →
      ∃ h : A →+ A, ∀ x, h (l • x) = g x)
    (f : A →+ A) (a : ℤ)
    (scalar : ∀ x, l • x = 0 → f x = a • x) :
    ∃ h : A →+ A, f = a • AddMonoidHom.id A + l • h := by
  obtain ⟨h, hh⟩ := quotient (f - a • AddMonoidHom.id A) (by
    intro x hx
    simp [scalar x hx])
  refine ⟨h, ?_⟩
  ext x
  have he : h (l • x) = f x - a • x := by simpa using hh x
  rw [map_nsmul] at he
  simpa only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.id_apply] using
    (show f x = a • x + l • h x by rw [he, add_comm, sub_add_cancel])

/-- Work in the actual endomorphism ring, so the factor remains algebraic. -/
theorem geometric_scalar_mod_factor {E : Type*} [Ring E]
    {A : Type*} [AddCommGroup A] [Module E A] (l : ℕ)
    (quotient : ∀ g : E, (∀ x : A, l • x = 0 → g • x = 0) →
      ∃ h : E, g = l • h)
    (f : E) (a : ℤ) (scalar : ∀ x : A, l • x = 0 → f • x = a • x) :
    ∃ h : E, f = a • (1 : E) + l • h := by
  obtain ⟨h, hh⟩ := quotient (f - a • (1 : E)) (by
    intro x hx
    rw [sub_smul, smul_assoc, one_smul, scalar x hx, sub_self])
  exact ⟨h, by rw [← hh, add_comm, sub_add_cancel]⟩

theorem scalar_from_quotient_lift {E : Type*} [Ring E]
    {A : Type*} [AddCommGroup A] [Module E A] [FaithfulSMul E A] (l : ℕ)
    (lift : ∀ g : E, (∀ x : A, l • x = 0 → g • x = 0) →
      ∃ h : E, ∀ x : A, h • (l • x) = g • x)
    (f : E) (a : ℤ) (scalar : ∀ x : A, l • x = 0 → f • x = a • x) :
    ∃ h : E, f = a • (1 : E) + l • h := by
  refine geometric_scalar_mod_factor (A := A) l ?_ f a scalar
  intro g hg
  obtain ⟨h, hh⟩ := lift g hg
  refine ⟨h, FaithfulSMul.eq_of_smul_eq_smul (fun x : A => ?_)⟩
  calc
    g • x = h • (l • x) := (hh x).symm
    _ = l • (h • x) := smul_comm h l x
    _ = (l • h) • x := (smul_assoc l h x).symm

end Q473Plus.K03
