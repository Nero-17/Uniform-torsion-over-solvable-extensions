import SearchProgramCount
namespace Q473Plus.Effect.FiniteProof
open Degree Payload.GeometricFamily
variable {α I : Type} [DecidableEq α] [Encodable α] [Fintype I]
    (root : I → ℕ → α)
    (verify : I → ℕ → α → Instruction α → ℕ → Bool)
    (D : ℕ)
    (halt : ∀ i e, 1 ≤ e → e ≤ D → CanPost (parseCode (verify i e)) (root i e))

theorem searchVerifiedCount {K : Type} [Field K] [CharZero K]
    {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K))
    (family : I → ℕ → α → Ranked K)
    (same : ∀ i e, 1 ≤ e → e ≤ D →
      (family i e (root i e)).family = (cutRanked (eqs i) e).family)
    (safe : ∀ i e, 1 ≤ e → e ≤ D → ∀ x u t, verify i e x u t = true →
      ∀ k, postOccurs (family i e) x k → sampleCheck (postOccurs (family i e)) k u)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points (eqs i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ searchProgramBound root (fun i e => parseCode (verify i e)) D halt := by
  refine searchProgramCount root (fun i e => parseCode (verify i e)) D halt eqs ?_ hd chart cover
  intro i e lo hi
  rw [← same i e lo hi]
  exact post_result (verify i e) (family i e) (safe i e lo hi) (root i e) (halt i e lo hi)

#print axioms searchVerifiedCount
end Q473Plus.Effect.FiniteProof
