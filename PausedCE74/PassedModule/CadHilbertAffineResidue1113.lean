import CadHilbertCoefficientJoin

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open MvPolynomial

set_option maxHeartbeats 1800000 in
theorem hilbert_affine_residue1113 {g d N : ℕ} (i : Member g d)
    {k : Type} [Field k] [NumberField k] (ζ : k) (prim : IsPrimitiveRoot ζ N)
    (coeffOnto : Function.Surjective (aeval (R := ℚ) (fun _ : Unit => ζ)))
    {A : Type} [CommRing A] [Algebra ℚ A] [Algebra k A] [IsScalarTower ℚ k A]
    {ι : Type} (π : MvPolynomial ι k →ₐ[k] A) (onto : Function.Surjective π)
    (v : A →ₐ[ℚ] i.K) :
    evaluationResidue1113 v =
      IntermediateField.adjoin ℚ (Set.range (fun t : Option ι =>
        v (t.elim (algebraMap k A ζ) (fun j => π (X j))))) ∧
    ∃ j : k →ₐ[ℚ] evaluationResidue1113 v,
      Function.Injective j ∧ (∀ a, (j a : i.K) = v (algebraMap k A a)) ∧
      Module.finrank ℚ k ≤ Module.finrank ℚ (evaluationResidue1113 v) ∧
      Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
      Module.finrank (evaluationResidue1113 v) i.K ≤ d := by
  have hζ : Algebra.adjoin ℚ ({ζ} : Set k) = ⊤ := by
    have hr : Set.range (fun _ : Unit => ζ) = ({ζ} : Set k) := by
      ext a
      simp
    rw [← hr, Algebra.adjoin_range_eq_range_aeval]
    apply top_unique
    intro a _
    exact coeffOnto a
  have hc : Algebra.adjoin k (Set.range (fun j : ι => π (X j))) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have eq : aeval (R := k) (fun j : ι => π (X j)) = π := by
      apply MvPolynomial.algHom_ext
      intro j
      simp
    rw [eq]
    apply top_unique
    intro a _
    exact onto a
  exact cyclotomic_residue1113 i ζ prim (IsScalarTower.toAlgHom ℚ k A)
    (fun j => π (X j)) (hilbert_coefficient_join1113 ζ hζ _ hc) v

end Q473Plus.Cad
