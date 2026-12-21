import Q473Plus.GeometricMarkings

namespace Q473Plus.Cad

theorem polar_pullback_cancel1113 {A B AD BD : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup AD] [AddCommGroup BD]
    (N : ℕ) (sur : Function.Surjective (fun x : A => N • x))
    (f : A ≃+ B) (dual : BD ≃+ AD) (p : A →+ AD) (q : B →+ BD)
    (pull : ∀ x, N • dual (q (f x)) = N • p x) :
    (∀ x, dual (q (f x)) = p x) ∧
    (∀ y, dual.symm (p (f.symm y)) = q y) := by
  have eq (x : A) : dual (q (f x)) = p x := by
    obtain ⟨z, rfl⟩ := sur x
    simp only [map_nsmul]
    exact pull z
  refine ⟨eq, ?_⟩
  intro y
  rw [← eq (f.symm y), f.apply_symm_apply, dual.symm_apply_apply]

end Q473Plus.Cad
