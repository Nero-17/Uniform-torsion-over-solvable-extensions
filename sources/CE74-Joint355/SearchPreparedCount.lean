import CommonPrepare
import SearchProgramCount
namespace Q473Plus.Effect.FiniteProof
open Machine Degree Payload.GeometricFamily
variable {α I : Type} [DecidableEq α] [Encodable α] [Fintype I]
    {K : Type} [Field K] [CharZero K]
    (root : I → ℕ → α)
    (verify : I → ℕ → α → Instruction α → ℕ → Bool)
    (D : ℕ)
    (good : I → ℕ → α → Prop) (rank : I → ℕ → α → ℕ × ℕ)
    (step : ∀ i e, 1 ≤ e → e ≤ D → ∀ x, good i e x →
      Preparation (verify i e) (good i e) (rank i e) (rank i e x) x)
    (initial : ∀ i e, 1 ≤ e → e ≤ D → good i e (root i e))

include step initial in
theorem searchPreparedHalt (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D) :
    CanPost (parseCode (verify i e)) (root i e) :=
  preparationHalt (verify i e) (good i e) (rank i e) (step i e lo hi)
    (root i e) (initial i e lo hi)

theorem searchPreparedCount
    {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K))
    (occ : I → ℕ → α → ℕ → Prop)
    (same : ∀ i e, 1 ≤ e → e ≤ D → ∀ m,
      (cutRanked (eqs i) e).family.occurs m → occ i e (root i e) m)
    (safe : ∀ i e, 1 ≤ e → e ≤ D → ∀ x u t, verify i e x u t = true →
      ∀ k, occ i e x k → sampleCheck (occ i e) k u)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points (eqs i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ searchProgramBound root (fun i e => parseCode (verify i e)) D
      (searchPreparedHalt root verify D good rank step initial) := by
  classical
  refine searchProgramCount root (fun i e => parseCode (verify i e)) D
    (searchPreparedHalt root verify D good rank step initial) eqs ?_ hd chart cover
  intro i e lo hi b hb
  let F := (cutRanked (eqs i) e).family
  let N := postBound (parseCode (verify i e)) (root i e)
    (searchPreparedHalt root verify D good rank step initial i e lo hi)
  have bd (s : Finset (F.points b)) : s.card ≤ N :=
    preparationBound (verify i e) (good i e) (rank i e) (occ i e) (safe i e lo hi)
      (step i e lo hi) (root i e) (initial i e lo hi) s.card
      (same i e lo hi s.card (F.sample hb s Subtype.val Subtype.val_injective))
  have fin : Finite (F.points b) := by
    by_contra hf
    let : Infinite (F.points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (F.points b) (N + 1)
    exact (Nat.not_succ_le_self _) (hs ▸ bd s)
  let := Fintype.ofFinite (F.points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using bd Finset.univ⟩

#print axioms searchPreparedCount
end Q473Plus.Effect.FiniteProof
