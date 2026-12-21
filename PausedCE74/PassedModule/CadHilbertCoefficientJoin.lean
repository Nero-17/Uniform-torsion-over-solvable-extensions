import CadCyclotomicResidue1113

namespace Q473Plus.Cad

theorem hilbert_coefficient_join1113 {k A ι : Type} [Field k] [NumberField k]
    [CommRing A] [Algebra ℚ A] [Algebra k A] [IsScalarTower ℚ k A]
    (ζ : k) (hζ : Algebra.adjoin ℚ ({ζ} : Set k) = ⊤)
    (c : ι → A) (hc : Algebra.adjoin k (Set.range c) = ⊤) :
    Algebra.adjoin ℚ (Set.range (fun t : Option ι => t.elim (algebraMap k A ζ) c)) = ⊤ := by
  let S := Algebra.adjoin ℚ (Set.range (fun t : Option ι => t.elim (algebraMap k A ζ) c))
  have coeff : ∀ z : k, algebraMap k A z ∈ S := by
    have h : Algebra.adjoin ℚ ({ζ} : Set k) ≤ S.comap (IsScalarTower.toAlgHom ℚ k A) := by
      apply Algebra.adjoin_le
      rintro z (rfl : z = ζ)
      exact Algebra.subset_adjoin ⟨none, rfl⟩
    rw [hζ] at h
    exact fun z => h (show z ∈ (⊤ : Subalgebra ℚ k) from trivial)
  let T : Subalgebra k A := { S.toSubsemiring with algebraMap_mem' := coeff }
  have h : Algebra.adjoin k (Set.range c) ≤ T := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change c i ∈ S
    exact Algebra.subset_adjoin ⟨some i, rfl⟩
  rw [hc] at h
  apply top_unique
  intro x _
  exact h (show x ∈ (⊤ : Subalgebra k A) from trivial)

end Q473Plus.Cad
