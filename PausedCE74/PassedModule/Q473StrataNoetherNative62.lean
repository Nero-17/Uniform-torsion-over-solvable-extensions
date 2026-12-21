import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem noetherLiftsNative62 {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) [Nontrivial (MvPolynomial σ K ⧸ I)] :
    ∃ (s : ℕ) (g : MvPolynomial (Fin s) K →ₐ[K] (MvPolynomial σ K ⧸ I)),
      Function.Injective g ∧ g.Finite ∧
      ∃ (z : Fin s → MvPolynomial σ K) (D : ℕ), ∀ i,
        Ideal.Quotient.mk I (z i) = g (X i) ∧ (z i).totalDegree ≤ D := by
  classical
  obtain ⟨s,g,hi,hf⟩ := exists_finite_inj_algHom_of_fg K (MvPolynomial σ K ⧸ I)
  choose z hz using fun i : Fin s => Ideal.Quotient.mk_surjective (g (X i))
  refine ⟨s,g,hi,hf,z,Finset.univ.sup (fun i => (z i).totalDegree),?_⟩
  intro i
  exact ⟨hz i,Finset.le_sup (f := fun j => (z j).totalDegree) (Finset.mem_univ i)⟩

#print axioms noetherLiftsNative62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
