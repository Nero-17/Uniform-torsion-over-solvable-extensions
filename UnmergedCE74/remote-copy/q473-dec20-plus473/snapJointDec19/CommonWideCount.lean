import CommonWide
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [CharZero (F 0)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (check : ∀ x : WidthKey I D, wideTables J x → Instruction (wideTables J x) → ℕ → Bool)
    (cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

def wideRules (a : wideNode J D) (u : Instruction (ℕ ⊕ wideNode J D)) (t : ℕ) :=
  checkWithin check a u t || cross a u t

theorem wideCount [DecidableEq (wideNode J D)] [Encodable (wideNode J D)] (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : (wideNode J D) → Prop) (rank : (wideNode J D) → ℕ × ℕ)
    (step : ∀ b, good b → Preparation (rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D check cross)) (entryGood (inputDispatch J E D (wideStart J)) good)
      (entryRank (inputDispatch J E D (wideStart J)) rank) (rank b) (.inr b))
    (initial : ∀ x, good ((wideStart J) (inputChoice J E D x)))
    (insideSafe : ∀ x a u t, check x a u t = true → ∀ k, wideLocal J F cs f N x a k →
      sampleCheck (wideLocal J F cs f N x) k u)
    (crossSafe : ∀ a u t, cross a u t = true → ∀ m, (wideOccurs J F cs f N) a m →
      sampleCheck (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D (wideOccurs J F cs f N)) m u)
    {L : Type} [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L]
    (hd : Module.finrank (F 0) L ≤ D) {Y : Type}
    (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → Y) (cover : Function.Surjective chart) :
    let start : ∀ x ∈ (labels l D).map (Sum.inl : ℕ → ℕ ⊕ (wideNode J D)), entryGood (inputDispatch J E D (wideStart J)) good x := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,j,rfl⟩ := (mem_labels_iff l).mp hn
      exact dispatchInitial J E D (wideStart J) good initial i j
    Finite Y ∧ Nat.card Y ≤ batchProgramBound (batchRoot (I := I) Sum.inl D) D
      (post (parseCode (rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D check cross)))
        (preparationBatchTicket _ _ _ (entryStep (inputDispatch J E D (wideStart J)) (wideRules J D check cross) good rank step)
          ((labels l D).map Sum.inl) start).val []) := by
  refine dispatchedCount J E D c (wideOccurs J F cs f N) (wideStart J) (wideRules J D check cross) l allI good rank step initial
    (fun x => wideStartSound J F cs f N c zero (inputChoice J E D x)) ?_ hd chart cover
  intro a u t ok m hm
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact checkWithinSound check (wideLocal J F cs f N)
      (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D (wideOccurs J F cs f N))
      (fun _ _ => rfl) insideSafe a u t h m hm
  · exact crossSafe a u t h m hm
#print axioms wideCount
end Q473Plus.Effect.FiniteProof

namespace Q473Plus.Effect.FiniteProof
open Extend19
variable {I : Type} [DecidableEq I] {J : I → Type} {D : ℕ}
    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {check : ∀ x : WidthKey I D, wideTables J x → Instruction (wideTables J x) → ℕ → Bool}
    {cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {x : WidthKey I D} {a b d : wideTables J x} {m t : ℕ}
local notation "Ready" => Preparation (rootCheck entry (wideRules J D check cross)) good rank limit

theorem wideReadyLeaf (h : check x a (.leaf m) t = true) :
    Ready (.inr ⟨x,a⟩) := by
  apply Preparation.leaf (t := t) (d := m)
  exact Bool.or_eq_true_iff.mpr (.inl h)

theorem wideReadyExtend (h : check x a (.extend b) t = true) (hb : Ready (.inr ⟨x,b⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  refine Preparation.extend (t := t) ?_ hb
  apply Bool.or_eq_true_iff.mpr
  left
  simp [checkWithin,projectTag,h]

theorem wideReadySplit (h : check x a (.split b d) t = true)
    (hb : Ready (.inr ⟨x,b⟩)) (hd : Ready (.inr ⟨x,d⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  refine Preparation.split (t := t) ?_ hb hd
  apply Bool.or_eq_true_iff.mpr
  left
  simp [checkWithin,projectTag,h]
#print axioms wideReadyLeaf
#print axioms wideReadyExtend
#print axioms wideReadySplit
end Q473Plus.Effect.FiniteProof