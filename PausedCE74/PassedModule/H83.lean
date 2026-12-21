import G83Pair
namespace Audit.G82
theorem pullback_cancel_1395 {A B G : Type*} [AddCommGroup A] [AddCommGroup B] [CommGroup G] {p u : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    (f : A →+ B) (e : A →+ A →+ Additive G) (d : B →+ B →+ Additive G)
    (hA : ∀ x : A, (3 ^ u : ℕ) • x = 0)
    (h : ∀ x y, d (f (p • x)) (f (p • y)) = e (p • x) (p • y))
    (x y : A) : d (f x) (f y) = e x y := by
  have ht : ∀ g : A →+ Additive G, (3 ^ u : ℕ) • g y = 0 := by
    intro g
    rw [← map_nsmul, hA, map_zero]
  have ha := ht ((d (f x)).comp f)
  have hb := ht (e x)
  have hc := h x y
  simp only [map_nsmul, AddMonoidHom.smul_apply, smul_smul, ← pow_two] at hc
  exact congrArg Additive.ofMul (cancel_square_on_mu hp hne (x := (d (f x) (f y)).toMul) (y := (e x y).toMul) (u := u) (congrArg Additive.toMul ha) (congrArg Additive.toMul hb) (congrArg Additive.toMul hc))
end Audit.G82
