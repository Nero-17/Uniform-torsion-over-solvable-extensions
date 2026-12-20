import HilbertAffineEquiv

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial

theorem hilbert_finite_presentation (K A : Type) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ n : ℕ, ∃ x : Fin n → A, ∃ eqns : Finset (MvPolynomial (Fin n) K),
      Algebra.adjoin K (Set.range x) = ⊤ ∧
      Ideal.span (eqns : Set (MvPolynomial (Fin n) K)) =
        RingHom.ker (aeval (R := K) x) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let x : Fin s.card → A := fun i => (s.equivFin.symm i).val
  have hr : Set.range x = (s : Set A) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).property
    · intro ha
      exact ⟨s.equivFin ⟨a, ha⟩, by simp [x]⟩
  obtain ⟨eqns, he⟩ := IsNoetherian.noetherian (RingHom.ker (aeval (R := K) x))
  exact ⟨s.card, x, eqns, by rw [hr]; exact hs, he⟩

theorem hilbert_finite_affine_equiv (K A : Type) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ n : ℕ, ∃ x : Fin n → A, ∃ eqns : Finset (MvPolynomial (Fin n) K),
      ∀ (L : Type) [Field L] [Algebra K L],
      ∃ E : markedPoints (Spec.map (CommRingCat.ofHom (algebraMap K A))) L ≃
        {z : Fin n → L // ∀ e ∈ eqns, aeval z e = 0},
        ∀ y i, (E y).val i = (Spec.preimage y.val).hom (x i) := by
  obtain ⟨n, x, eqns, full, presentation⟩ := hilbert_finite_presentation K A
  refine ⟨n, x, eqns, ?_⟩
  intro L _ _
  exact hilbert_affine_equiv (L := L) x full eqns presentation

end Q473Plus.Effect.Payload
