import Q473Plus.Effect.ModelGI
import Q473Plus.Effect.SmoothFieldFiber
import Q473Plus.Effect.SmoothLower
namespace Q473Plus.Effect.RelativeConstants
open AlgebraicGeometry Order
open scoped TensorProduct
set_option maxHeartbeats 1600000
theorem smooth_upper (n : ℕ) (E S : Type) [Field E] [CommRing S] [Algebra E S]
    [Algebra.IsStandardSmoothOfRelativeDimension n E S] : ringKrullDim S ≤ n := by
  obtain ⟨g,hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n E S
  let P := MvPolynomial (Fin n) E
  let : Algebra P S := g.toRingHom.toAlgebra
  have : Algebra.Etale P S := hg
  have mono : StrictMono (PrimeSpectrum.comap (algebraMap P S)) := by
    intro x y h
    refine lt_of_le_of_ne (Ideal.comap_mono h.le) ?_
    intro eq
    exact h.ne (PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq
      (R := P) x.asIdeal y.asIdeal h.le (congrArg PrimeSpectrum.asIdeal eq)))
  have bd : ringKrullDim S ≤ ringKrullDim P := krullDim_le_of_strictMono _ mono
  unfold P at bd
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField E)] at bd
  simpa using bd
#print axioms smooth_upper
theorem as_ring_sm {E S : Type} [Field E] [CommRing S] [Algebra E S] {n : ℕ}
    (h : Algebra.IsStandardSmoothOfRelativeDimension n E S) :
    RingHom.IsStandardSmoothOfRelativeDimension n (algebraMap E S) := by
  unfold RingHom.IsStandardSmoothOfRelativeDimension
  have eq : (algebraMap E S).toAlgebra = ‹Algebra E S› := by
    apply Algebra.algebra_ext
    intro r
    rfl
  rw [eq]
  exact h
theorem spread_smooth_gi (n : ℕ) (A B K Ω : Type) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    [Algebra.IsStandardSmoothOfRelativeDimension n A B]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [IsDomain (K ⊗[A] B)] [IsDomain ((K ⊗[A] B) ⊗[K] Ω)]
    (inj : Function.Injective (algebraMap A B)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[A] B)))) := by
  obtain ⟨a,ha,h⟩ := spread_affine_gi K Ω inj
  refine ⟨a,ha,?_⟩
  intro E _ _ hn
  obtain ⟨r,hr,_⟩ := Payload.affine_dimension K (K ⊗[A] B)
  have le := smooth_upper n K (K ⊗[A] B)
  rw [hr] at le
  obtain ⟨sm,red⟩ := smooth_field_fiber n A B E
  apply h E hn r ((ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm A B K).toRingEquiv).trans hr) red
  intro V hv
  exact le.trans (Payload.smooth_component_lower E (E ⊗[A] B) (n := n)
    (as_ring_sm sm) V hv)
#print axioms spread_smooth_gi
end Q473Plus.Effect.RelativeConstants
