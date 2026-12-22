import Q473Plus.Effect.OrthoBetti
import Q473Plus.Effect.BettiChange
namespace Q473Plus.Effect.RankTables
open Q473.ModelBridge Matrix Module

theorem real_betti_coordinates {R S T U : Type} [Ring R] [Algebra ℚ R] [StarRing R]
    [Ring S] [AddCommGroup T] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {n : ℕ} {L : Subring R}
    (e : S ≃+* L) (r : S →+* Module.End ℤ T) (b : T ≃ₗ[ℤ] (Fin n → ℤ))
    (u : Basis (Fin n) ℝ U) (a : R →+* Module.End ℝ U)
    (faithful : Function.Injective a)
    (rosati : ∀ x v w, inner ℝ (a x v) w = inner ℝ v (a (star x) w))
    (inc : T →+ U) (matchBasis : ∀ i, inc (b.symm (Pi.single i 1)) = u i)
    (compat : ∀ s t, inc (r s t) = a (e s).val (inc t)) :
    ∃ f : R →ₐ[ℚ] Matrix (Fin n) (Fin n) ℝ,
      Function.Injective f ∧ (∀ x, f (star x) = (f x)ᴴ) ∧
      ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ,
        ∀ s, P.val * (Int.castRingHom ℝ).mapMatrix (matrixAction r b s) =
          f (e s).val * P.val := by
  obtain ⟨w,f,hf,adj,eq⟩ := ortho_betti u a faithful rosati
  obtain ⟨P,hP⟩ := betti_change r b (fun s => a (e s).val) u w inc matchBasis compat
  exact ⟨f,hf,adj,P,fun s => by rw [eq]; exact hP s⟩

end Q473Plus.Effect.RankTables
