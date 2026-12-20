import NumericOutput
import Q473Plus.Effect.AffineSeparation
namespace Q473Plus.Effect.Payload
open GeometricFamily.Ranked.BoxChart PrimeSpectrum

theorem numericPrimeLift {K J : Type} [Field K] [Finite J]
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (A : Set (MvPolynomial J K))
    (fin : (zeroLocus (Ideal.span A : Set (MvPolynomial J K))).Finite)
    (p : PrimeSpectrum (MvPolynomial J K))
    (hp : p ∈ zeroLocus (Ideal.span A : Set (MvPolynomial J K))) :
    ∃ x : J → L, (∀ f ∈ A, MvPolynomial.aeval x f = 0) ∧
      RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom = p.asIdeal := by
  have sub : Ideal.span A ≤ p.asIdeal := hp
  have hf : (zeroLocus (p.asIdeal : Set (MvPolynomial J K))).Finite :=
    fin.subset (fun _ h => fun _ hm => h (sub hm))
  haveI := finite_closed_quotient K _ p.asIdeal hf
  haveI : p.asIdeal.IsMaximal := by
    apply Ideal.Quotient.maximal_of_isField
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro a ha
    have inj : Function.Injective (LinearMap.mul K (MvPolynomial J K ⧸ p.asIdeal) a) := by
      intro x y h
      exact mul_left_cancel₀ ha h
    exact (LinearMap.surjective_of_injective inj) 1
  obtain ⟨f,hf⟩ := affine_point (K := K) L p.asIdeal
  let x : J → L := fun i => f (MvPolynomial.X i)
  have eq : MvPolynomial.aeval x = f := by ext i; simp [x]
  refine ⟨x,?_,by rw [eq,hf]⟩
  intro a ha
  rw [eq]
  change a ∈ RingHom.ker f.toRingHom
  rw [hf]
  exact sub (Ideal.subset_span ha)
end Q473Plus.Effect.Payload
