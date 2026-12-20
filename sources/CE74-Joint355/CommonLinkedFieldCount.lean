import CommonReservedFieldCount
import CommonReserved
import CommonCurrentTest
import CommonBoundChildrenCount
import CommonBindChildren
import CommonBranchStrata
import CommonStratifiedCount
import SearchProject21Diagram
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (tables : ∀ n, (ℕ → F n) → List (wideNode J D))
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))


def matchTrace {A C : Type} [DecidableEq A] (output : A → C → A × List A)
    (trace : A → C → Bool) (a b : A) (fs : List A) (c : C) : Bool :=
  decide ((b,fs) = output a c) && trace a c

theorem matchTrace_spec {A C : Type} [DecidableEq A] (output : A → C → A × List A)
    (trace : A → C → Bool) (a b : A) (fs : List A) (c : C) :
    matchTrace output trace a b fs c = true ↔ (b,fs) = output a c ∧ trace a c = true := by
  simp [matchTrace]

local notation "N" => reserve J D F cs f tables

theorem linkedFieldCount {C : Type} [Encodable C]
    (diagram : ∀ a : wideNode J D, wideNode J D → List (wideNode J D) → C → Diagram (F a.2.1))
    (output : wideNode J D → C → wideNode J D × List (wideNode J D))
    (trace : wideNode J D → C → Bool)
    (geo : ∀ a b fs c', (b,fs) = output a c' → trace a c' = true → (diagram a b fs c').tests.Valid fs.length →
      ∀ m (p : ImageCoordinates J F cs f N a (Finset.range m)), GeoInput J F cs f N a b fs (diagram a b fs c') m p)
    (decoder : letI := wideDecidableEq J D
               letI := wideEncodable J D
               proj = Project19.read (currentTest F z P rep (fun a : wideNode J D => a.2.1) diagram (matchTrace output trace)))
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : wideNode J D → Prop) (rank : wideNode J D → ℕ × ℕ)
    (strata : ∀ x (a : wideTables J x), good ⟨x,a⟩ →
      ∃ qs, ∀ v ∈ wideCells J D (x := x) qs a,
        wideTableZero J D F cs f N x v ∨
        (good ⟨x,v⟩ ∧ Prod.Lex (· < ·) (· < ·) (rank ⟨x,v⟩) (rank ⟨x,a⟩)) ∨
        ∃ k u cert b fs, (⟨x,v⟩ : wideNode J D) ∈ tables v.1 (layerCoeff F cs f N v.1) ∧
          (u = ⟨x,v.1+k,v.2⟩ ∨
           ∃ l, (Lift19.out21 J e x (v.1+k,v.2) l).2 = u ∧
             ∀ q ∈ Lift19.tests21 J F cs f N e x (v.1+k,v.2) l,
               holds id q (Empty.elim : Empty → AlgebraicClosure (F (v.1+k)))) ∧
          (b,fs) = output u cert ∧ trace u cert = true ∧ (diagram u b fs cert).tests.Valid fs.length ∧
          ∀ y ∈ b::fs, good y ∧ Prod.Lex (· < ·) (· < ·) (rank y) (rank ⟨x,a⟩))
    (initial : ∀ x, good (wideStart J (inputChoice J E D x))) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let roots := (labels l D).map (Sum.inl : ℕ → ℕ ⊕ wideNode J D)
    let verify := rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep) (geometricRules proj (Lift19.read21 J F cs f N e z P rep (D := D))))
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
  refine reservedFieldCount F J E D c cs f tables e z P rep proj diagram (matchTrace output trace) ?_ decoder zero l allI good rank ?_ initial
  · intro a b fs c' ok
    obtain ⟨eq,tr⟩ := (matchTrace_spec _ _ _ _ _ _).mp ok
    exact geo a b fs c' eq tr
  · intro x a ha
    obtain ⟨qs,h⟩ := strata x a ha
    refine ⟨qs,?_⟩
    intro v hv
    rcases h v hv with dim | lt | ⟨k,u,cert,b,fs,mem,br,eq,tr,valid,low⟩
    · exact .inl dim
    · exact .inr (.inl lt)
    exact .inr (.inr ⟨k,u,cert,b,fs,mem,br,(matchTrace_spec _ _ _ _ _ _).mpr ⟨eq,tr⟩,valid,low⟩)
#print axioms linkedFieldCount
end Q473Plus.Effect.FiniteProof
