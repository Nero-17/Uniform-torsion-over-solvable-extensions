import CadEvaluationResidue1113
namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem member_coordinates_determine_evaluation1113 {g d n : ℕ} (i : Member g d)
    {A Ω : Type} [CommRing A] [Algebra ℚ A] [Field Ω]
    (emb : i.K →+* Ω) (q : MvPolynomial (Fin n) ℚ →ₐ[ℚ] A)
    (sur : Function.Surjective q) (v w : A →ₐ[ℚ] i.K)
    (collision : ∀ j, emb (v (q (MvPolynomial.X j))) = emb (w (q (MvPolynomial.X j)))) :
    v = w ∧ evaluationResidue1113 v = evaluationResidue1113 w ∧
      ∀ r : A, emb (v r) = emb (w r) := by
  have eq : v.comp q = w.comp q := by
    apply MvPolynomial.algHom_ext
    intro j
    exact emb.injective (collision j)
  have h : v = w := by
    apply AlgHom.ext
    intro r
    obtain ⟨P,rfl⟩ := sur r
    exact DFunLike.congr_fun eq P
  subst w
  exact ⟨rfl,rfl,fun _ => rfl⟩

end Q473Plus.Cad
