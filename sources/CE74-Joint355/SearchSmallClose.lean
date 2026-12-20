import SearchPathEnd
import SearchChart

namespace Q473Plus.Effect.FiniteProof
open Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query

variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    {r p : BranchPath → ℕ}
    (chart : ∀ x : BranchPath, Query R (Fin (r x) ⊕ Fin (p x)))
    (enabled : BranchPath → Bool)

def checkedPathLeaf (x : BranchPath) (d : ℕ) : Bool :=
  enabled x && solve (fibreLeaf one (chart x) d)

include ho correct in
theorem checkedPathLeaf_small
    (coords : ∀ x, enabled x = true →
      ∀ b,
      ∀ m : ℕ, (Fin m ↪ (pathFamily root A x).family.points b) →
      ∃ (z : Fin (p x) → Ω) (v : Fin m → Fin (r x) → Ω), Function.Injective v ∧
        ∀ i, holds c (chart x) (Sum.elim (v i) z)) :
    ∀ x d, checkedPathLeaf one solve chart enabled x d = true →
      Degree.familyBound (pathFamily root A x).family d := by
  intro x d ok b hb
  obtain ⟨en, pass⟩ := Bool.and_eq_true_iff.mp ok
  have limit (m : ℕ) (e : Fin m ↪ (pathFamily root A x).family.points b) : m ≤ d := by
    obtain ⟨z, v, inj, mem⟩ := coords x en b m e
    exact fibreLeaf_sound c one ho solve correct (chart x) d pass z v inj mem
  have fin : Finite ((pathFamily root A x).family.points b) := by
    by_contra h
    letI : Infinite ((pathFamily root A x).family.points b) := ⟨h⟩
    exact Nat.not_succ_le_self d (limit (d+1)
      ((show Fin (d+1) ↪ ℕ from ⟨Fin.val, Fin.val_injective⟩).trans (Infinite.natEmbedding _)))
  letI := fin
  exact ⟨fin, limit _ (Finite.equivFin _).symm.toEmbedding⟩

#print axioms checkedPathLeaf_small
end Q473Plus.Effect.FiniteProof
