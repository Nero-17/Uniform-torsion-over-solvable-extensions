import Q473Plus.Effect.PrincipalDrop
import Q473Plus.Effect.QuotFiber
import Q473Plus.Effect.HitDim
namespace Q473Plus.Effect
open PrimeSpectrum
open scoped TensorProduct
theorem uniform_drop (A K S : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing S] [IsDomain S] [Algebra A S] [Algebra.FiniteType A S]
    (inj : Function.Injective (algebraMap A S)) (s : S) (hs : s ≠ 0) (r : A) (hr : r ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ r ∣ a ∧ ∀ p ∈ basicOpen a,
      topologicalKrullDim ↥((@Subtype.val _ (fun x => x ∈ comap (algebraMap A S) ⁻¹' {p})) ⁻¹'
      (basicOpen s : Set (PrimeSpectrum S))ᶜ) < ringKrullDim (S ⊗[A] K) := by
  obtain ⟨b,hb,bd⟩ := spread_dimension A K (S ⧸ Ideal.span {s})
  refine ⟨r*b,mul_ne_zero hr hb,dvd_mul_right _ _,?_⟩
  intro p hp
  rw [Q473Plus.Dominance.quotFiber_dim]
  apply lt_of_le_of_lt _ (RelativeConstants.principal_generic_drop A K S inj s hs)
  apply bd p.asIdeal.ResidueField
  intro h
  exact hp (p.asIdeal.mul_mem_left r (Ideal.algebraMap_residueField_eq_zero.mp h))
#print axioms uniform_drop
end Q473Plus.Effect
