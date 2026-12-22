import Q473Plus.Effect.RootVariable
import Q473Plus.Effect.RootConjugate
import Q473Plus.Effect.PrimitiveTest
import Q473Plus.Effect.LevelCoefficient
namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.RankTables

def eliminateRoot (N : ℕ) (q : Query ℕ Empty) : Query ℕ Empty :=
  .some 1 (.both (primitiveTest N) (rootVariable (.inl 0) q))

theorem eliminateRoot_spec {N : ℕ} (hn : 0 < N) {ζ : AlgebraicClosure ℚ}
    (hz : IsPrimitiveRoot ζ N) (q : Query ℕ Empty) :
    holds (fun _ : ℕ => (1 : AlgebraicClosure ℚ)) (eliminateRoot N q)
      (Empty.elim : Empty → AlgebraicClosure ℚ) ↔
    holds (fun i => ζ ^ i) q (Empty.elim : Empty → AlgebraicClosure ℚ) := by
  simp only [eliminateRoot, holds, primitiveTest_spec (fun _ : ℕ => (1 : AlgebraicClosure ℚ)) rfl hn, holds_rootVariable (fun _ : ℕ => (1 : AlgebraicClosure ℚ)) rfl,
    Sum.elim_inl]
  constructor
  · rintro ⟨x,hx,hq⟩
    exact (root_sentence hn hx hz q).mp hq
  · intro h
    exact ⟨fun _ => ζ,hz,h⟩

def solveLevel (decideACF : Query ℕ Empty → Bool) (m : ℕ) (q : Query ℕ Empty) : Bool :=
  decideACF (eliminateRoot (level m) q)

theorem solveLevel_correct (decideACF : Query ℕ Empty → Bool)
    (decision : ∀ q, decideACF q = true ↔ holds (fun _ : ℕ => (1 : AlgebraicClosure ℚ)) q
        (Empty.elim : Empty → AlgebraicClosure ℚ))
    (elementary : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω] [IsAlgClosed Ω],
      ∀ (c : ℕ → AlgebraicClosure ℚ) (q : Query ℕ Empty),
      holds c q (Empty.elim : Empty → AlgebraicClosure ℚ) ↔ holds c q (Empty.elim : Empty → Ω))
    (m : ℕ) (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω] [IsAlgClosed Ω]
    (q : Query ℕ Empty) :
    solveLevel decideACF m q = true ↔ holds (levelCoefficient m) q (Empty.elim : Empty → Ω) := by
  unfold solveLevel
  rw [decision, ← elementary Ω]
  exact eliminateRoot_spec (by unfold level; positivity) (canonical_level_root m).choose_spec q
end Q473Plus.Effect.Atlas.Query
