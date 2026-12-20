import CommonWideCount
import SearchRootWideFirst
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [CharZero (F 0)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (check : ∀ x : WidthKey I D, wideTables J x → Instruction (wideTables J x) → ℕ → Bool)
    (cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

theorem wideFirstCount (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : wideNode J D → Prop) (rank : wideNode J D → ℕ × ℕ)
    (step : letI := wideDecidableEq J D
            ∀ b, good b → Preparation (rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D check cross))
              (entryGood (inputDispatch J E D (wideStart J)) good)
              (entryRank (inputDispatch J E D (wideStart J)) rank) (rank b) (.inr b))
    (initial : ∀ x, good (wideStart J (inputChoice J E D x)))
    (insideSafe : ∀ x a u t, check x a u t = true → ∀ k, wideLocal J F cs f N x a k →
      sampleCheck (wideLocal J F cs f N x) k u)
    (crossSafe : ∀ a u t, cross a u t = true → ∀ m, wideOccurs J F cs f N a m →
      sampleCheck (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D (wideOccurs J F cs f N)) m u) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let roots := (labels l D).map (Sum.inl : ℕ → ℕ ⊕ wideNode J D)
    let verify := rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D check cross)
    let run := fun n => post (parseCode verify) ((Encodable.decode (α := List ℕ) n).getD []) []
    ∃ n, (∀ x ∈ roots, x ∈ (run n).map Prod.fst) ∧
      (∀ k < n, ¬ (∀ x ∈ roots, x ∈ (run k).map Prod.fst)) ∧
      ∀ (L : Type) [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L],
      Module.finrank (F 0) L ≤ D → ∀ (Y : Type)
      (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → Y),
      Function.Surjective chart → Finite Y ∧ Nat.card Y ≤
        batchProgramBound (batchRoot (I := I) Sum.inl D) D (run n) := by
  letI := wideDecidableEq J D
  letI := wideEncodable J D
  obtain ⟨n,hn,hit,first⟩ := wideFirst J E D (wideRules J D check cross) l good rank step initial
  refine ⟨n,hit,first,?_⟩
  intro L _ _ _ hd Y chart cover
  have count := wideCount F J E D c cs f N check cross zero l allI good rank step initial
    insideSafe crossSafe hd chart cover
  dsimp only at count
  rw [hn] at count
  exact count
#print axioms wideFirstCount
end Q473Plus.Effect.FiniteProof