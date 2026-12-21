import Mathlib.Algebra.Group.Hom.Basic

namespace Q473Plus.HilbertConeGraph

theorem hilbert_polar_cancel {A D : Type*} [AddCommGroup A] [AddCommGroup D]
    (n : ℕ) (surj : Function.Surjective (fun x : A => n • x))
    (f g : A →+ D) (h : ∀ x, n • f x = n • g x) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := surj x
  exact (map_nsmul f n y).trans ((h y).trans (map_nsmul g n y).symm)

end Q473Plus.HilbertConeGraph
