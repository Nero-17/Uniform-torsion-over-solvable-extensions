import CommonGeometryCount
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

theorem diagramFirstCount {C K : Type} [Field K] [Encodable C]
    (diagram : wideNode J D → wideNode J D → List (wideNode J D) → C → Diagram K)
    (trace : wideNode J D → C → Bool) (solve : Query K Empty → Bool)
    (correct : ∀ p, solve p = true ↔ holds id p (Empty.elim : Empty → AlgebraicClosure K))
    (geo : ∀ a b fs c', trace a c' = true → (diagram a b fs c').tests.Valid fs.length →
      ∀ m, wideOccurs J F cs f N a m → Realized (wideOccurs J F cs f N) b fs (diagram a b fs c') m)
    (decoder : letI := wideEncodable J D
               proj = Project19.read (setup21 diagram trace solve).test)
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : wideNode J D → Prop) (rank : wideNode J D → ℕ × ℕ)
    (step : letI := wideDecidableEq J D
            ∀ b, good b → Preparation (rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep) (geometricRules proj lift)))
              (entryGood (inputDispatch J E D (wideStart J)) good)
              (entryRank (inputDispatch J E D (wideStart J)) rank) (rank b) (.inr b))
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
  have hproj : ∀ a t b fs, proj a t = some (b,fs) → ∀ m, wideOccurs J F cs f N a m →
      Nonempty (Project19Fibre (wideOccurs J F cs f N) b fs m) := by
    rw [decoder]
    exact projectOK21 _ diagram trace solve correct geo
  exact geometryFirstCount F J E D c cs f N e z P rep proj lift zero l allI good rank step initial hproj liftOK

#print axioms diagramFirstCount
end Q473Plus.Effect.FiniteProof
