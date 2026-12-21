import H83

namespace Audit.G82

theorem cartier_integral_pullback {A B G : Type*}
    [AddCommGroup A] [AddCommGroup B] [CommGroup G]
    {p u : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    (f F : A →+ B) (hF : ∀ x, F x = p • f x)
    (μ : B →+ B →+ Additive G) (ν : A →+ A →+ Additive G)
    (hA : ∀ x : A, (3 ^ u : ℕ) • x = 0)
    (hpol : ∀ x, (μ (F x)).comp F = (p ^ 2 : ℕ) • ν x)
    (x y : A) : μ (f x) (f y) = ν x y := by
  refine pullback_cancel_1395 hp hne f ν μ hA ?_ x y
  intro a b
  have he := DFunLike.congr_fun (hpol a) b
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, hF] at he
  rw [map_nsmul, map_nsmul f, he]
  simp only [map_nsmul, AddMonoidHom.smul_apply, smul_smul, pow_two]

theorem cartier_transport_marking {A B G D : Type*}
    [AddCommGroup A] [AddCommGroup B] [CommGroup G]
    {p u : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    (f : A ≃+ B) (F : A →+ B) (hF : ∀ x, F x = p • f x)
    (μ : B →+ B →+ Additive G) (ν : A →+ A →+ Additive G)
    (hA : ∀ x : A, (3 ^ u : ℕ) • x = 0)
    (hpol : ∀ x, (μ (F x)).comp F = (p ^ 2 : ℕ) • ν x)
    (α : D → B) (x y : D) :
    ν (f.symm (α x)) (f.symm (α y)) = μ (α x) (α y) := by
  simpa using (cartier_integral_pullback hp hne f.toAddMonoidHom F hF
    μ ν hA hpol (f.symm (α x)) (f.symm (α y))).symm

end Audit.G82
