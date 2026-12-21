import Q473VolumeSingleRatio
namespace Q473Plus.Cad

/-- On a dense affine chart the coordinate algebra generates its fraction
field. A single common denominator in degree j suffices for the coordinates. -/
theorem volume_chart_fraction {R F I : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra ℂ R] [Algebra ℂ F] [Algebra R F] [IsScalarTower ℂ R F]
    [IsFractionRing R F] (coord : I → R)
    (span : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (V : Submodule ℂ F) (h : F)
    (lift : ∀ i, ∃ t : V, algebraMap R F (coord i) = t.val / h) :
    IntermediateField.adjoin ℂ (Set.range fun t : V => t.val / h) = ⊤ := by
  let T := IntermediateField.adjoin ℂ (Set.range fun t : V => t.val / h)
  let f : R →ₐ[ℂ] F := IsScalarTower.toAlgHom ℂ R F
  have le : Algebra.adjoin ℂ (Set.range coord) ≤ T.toSubalgebra.comap f := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change algebraMap R F (coord i) ∈ T
    obtain ⟨t, ht⟩ := lift i
    rw [ht]
    exact IntermediateField.subset_adjoin ℂ _ ⟨t, rfl⟩
  rw [span] at le
  have mem (x : R) : algebraMap R F x ∈ T :=
    le (show x ∈ (⊤ : Subalgebra ℂ R) from trivial)
  apply top_unique
  intro x _
  obtain ⟨a, b, _, eq⟩ := IsFractionRing.div_surjective R x
  have he : x = algebraMap R F a / algebraMap R F b := by first | exact eq | exact eq.symm
  rw [he]
  exact T.div_mem (mem a) (mem b)

theorem volume_chart_single_ratio {R F I : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra ℂ R] [Algebra ℂ F] [Algebra R F] [IsScalarTower ℂ R F]
    [IsFractionRing R F] (coord : I → R)
    (span : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (S : ℕ → Submodule ℂ F)
    (mul : ∀ m n, ∀ x ∈ S m, ∀ y ∈ S n, x * y ∈ S (m+n))
    (j : ℕ) (hj : 0 < j) (h : F) (hh : h ∈ S j) (hn : h ≠ 0)
    (regular : ∀ i, algebraMap R F (coord i) * h ∈ S j) (x : F) :
    ∃ n : ℕ, 0 < n ∧ ∃ a ∈ S n, ∃ b ∈ S n, b ≠ 0 ∧ x = a / b := by
  refine volume_single_ratio S mul j hj h hh hn ?_ x
  apply volume_chart_fraction coord span (S j) h
  intro i
  exact ⟨⟨_, regular i⟩, (mul_div_cancel_right₀ _ hn).symm⟩

#print axioms volume_chart_single_ratio
end Q473Plus.Cad

