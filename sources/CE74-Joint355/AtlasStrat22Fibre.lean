import Q473Plus.Effect.UniformDropField

namespace Q473Plus.Effect.FiniteProof
open PrimeSpectrum
open scoped TensorProduct

theorem atlasStrat22Fibre (A K B : Type) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.FiniteType A B]
    (inj : Function.Injective (algebraMap A B)) (b : B) (hb : b ≠ 0)
    (r : A) (hr : r ≠ 0) {n : ℕ} (pos : 0 < n)
    (dim : ringKrullDim (B ⊗[A] K) ≤ n) :
    ∃ a : A, a ≠ 0 ∧ r ∣ a ∧ n.pred < n ∧
      ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
        topologicalKrullDim ↥((basicOpen ((1 : E) ⊗ₜ[A] b) :
          Set (PrimeSpectrum (E ⊗[A] B)))ᶜ) ≤ n.pred := by
  obtain ⟨a,ha,div,drop⟩ := uniform_drop_field A K B inj b hb r hr
  refine ⟨a,ha,div,Nat.pred_lt pos.ne',?_⟩
  intro E _ _ he
  have h := lt_of_lt_of_le (drop E he) dim
  unfold topologicalKrullDim at h ⊢
  have bounds := Order.krullDim_lt_coe_iff.mp h
  unfold Order.krullDim
  exact iSup_le fun l => Nat.cast_le.mpr (Nat.le_pred_of_lt (bounds l))

#print axioms atlasStrat22Fibre
end Q473Plus.Effect.FiniteProof
