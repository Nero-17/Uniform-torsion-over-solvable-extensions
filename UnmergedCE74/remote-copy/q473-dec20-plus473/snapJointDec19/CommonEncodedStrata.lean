import CommonBranchStrata
import CommonStratifiedCount
import SearchProject21Diagram
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))
    (lift : wideNode J D → ℕ → Option (ℕ × wideNode J D))

theorem encodedStratifiedCount {C K : Type} [Field K] [Encodable C]
    (diagram : wideNode J D → wideNode J D → List (wideNode J D) → C → Diagram K)
    (trace : wideNode J D → C → Bool)
    [NumberField K] [Encodable K] [DecidableEq K]
    (w : K) (pol : Coeff) (hw : Payload.Represents pol w)
    (geo : ∀ a b fs c', trace a c' = true → (diagram a b fs c').tests.Valid fs.length →
      ∀ m, wideOccurs J F cs f N a m → Realized (wideOccurs J F cs f N) b fs (diagram a b fs c') m)
    (decoder : letI := wideEncodable J D
               proj = Project19.read (setup21 diagram trace (fieldDecision decideAtlas w pol hw)).test)
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : wideNode J D → Prop) (rank : wideNode J D → ℕ × ℕ)
    (strata : ∀ x (a : wideTables J x), good ⟨x,a⟩ →
      ∃ qs, ∀ v ∈ wideCells J D (x := x) qs a,
        wideTableZero J D F cs f N x v ∨
        (good ⟨x,v⟩ ∧ Prod.Lex (· < ·) (· < ·) (rank ⟨x,v⟩) (rank ⟨x,a⟩)) ∨
        ∃ k u cert b fs, (∀ i < k, supportBound (v.2.1 ++ v.2.2) ≤ N (v.1+i)) ∧
          (u = ⟨x,v.1+k,v.2⟩ ∨ ∃ j d, lift ⟨x,v.1+k,v.2⟩ j = some (d,u)) ∧
          trace u cert = true ∧ (diagram u b fs cert).tests.Valid fs.length ∧
          ∀ y ∈ b::fs, good y ∧ Prod.Lex (· < ·) (· < ·) (rank y) (rank ⟨x,a⟩))
    (initial : ∀ x, good (wideStart J (inputChoice J E D x)))
    (liftOK : ∀ a t d b, lift a t = some (d,b) → Branches19Tables (wideOccurs J F cs f N) a d b) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let roots := (labels l D).map (Sum.inl : ℕ → ℕ ⊕ wideNode J D)
    let verify := rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep) (geometricRules proj lift))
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
  refine branchStratifiedCount F J E D c cs f N e z P rep proj lift diagram trace w pol hw geo decoder zero l allI good rank ?_ initial liftOK
  intro x a ha
  obtain ⟨qs,h⟩ := strata x a ha
  refine ⟨qs,?_⟩
  intro v hv
  rcases h v hv with dim | lt | ⟨k,u,cert,b,fs,fits,br,tr,valid,low⟩
  · exact .inl dim
  · exact .inr (.inl lt)
  refine .inr (.inr ⟨k,u,Encodable.encode (b,fs,cert),b,fs,fits,br,?_,low⟩)
  rw [decoder]
  apply read_emit
  let q := setup21 diagram trace (fieldDecision decideAtlas w pol hw)
  have correct : ∀ p, q.solve p = true ↔ holds id p (Empty.elim : Empty → AlgebraicClosure K) :=
    fieldDecision_correct decideAtlas w pol hw decideAtlas_correct
  change q.test u b fs cert = true
  rw [SetUp.test, Bool.and_eq_true, Tests.run_spec _ _ correct]
  exact ⟨tr,valid⟩
#print axioms encodedStratifiedCount
end Q473Plus.Effect.FiniteProof
