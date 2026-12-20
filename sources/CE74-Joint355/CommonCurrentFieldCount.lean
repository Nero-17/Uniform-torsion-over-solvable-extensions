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
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))


theorem currentFieldCount {C : Type} [Encodable C]
    (diagram : ∀ a : wideNode J D, wideNode J D → List (wideNode J D) → C → Diagram (F a.2.1))
    (trace : wideNode J D → wideNode J D → List (wideNode J D) → C → Bool)
    (geo : ∀ a b fs c', trace a b fs c' = true → (diagram a b fs c').tests.Valid fs.length →
      ∀ m (p : ImageCoordinates J F cs f N a (Finset.range m)), GeoInput J F cs f N a b fs (diagram a b fs c') m p)
    (decoder : letI := wideDecidableEq J D
               letI := wideEncodable J D
               proj = Project19.read (currentTest F z P rep (fun a : wideNode J D => a.2.1) diagram trace))
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : wideNode J D → Prop) (rank : wideNode J D → ℕ × ℕ)
    (strata : ∀ x (a : wideTables J x), good ⟨x,a⟩ →
      ∃ qs, ∀ v ∈ wideCells J D (x := x) qs a,
        wideTableZero J D F cs f N x v ∨
        (good ⟨x,v⟩ ∧ Prod.Lex (· < ·) (· < ·) (rank ⟨x,v⟩) (rank ⟨x,a⟩)) ∨
        ∃ k u cert b fs, (∀ i < k, supportBound (v.2.1 ++ v.2.2) ≤ N (v.1+i)) ∧
          (u = ⟨x,v.1+k,v.2⟩ ∨
           ∃ l, (Lift19.out21 J e x (v.1+k,v.2) l).2 = u ∧
             ∀ q ∈ Lift19.tests21 J F cs f N e x (v.1+k,v.2) l,
               holds id q (Empty.elim : Empty → AlgebraicClosure (F (v.1+k)))) ∧
          trace u b fs cert = true ∧ (diagram u b fs cert).tests.Valid fs.length ∧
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
  let lift := Lift19.read21 J F cs f N e z P rep (D := D)
  have hproj : ∀ a t b fs, proj a t = some (b,fs) → ∀ m, wideOccurs J F cs f N a m →
      Nonempty (Project19Fibre (wideOccurs J F cs f N) b fs m) := by
    rw [decoder]
    apply currentSafe
    intro a b fs cert tr valid
    exact geoOfInput J F cs f N a b fs _ (geo a b fs cert tr valid)
  have liftOK := Lift19.read21_sound J F cs f N e z P rep (D := D)
  refine geometryFirstCount F J E D c cs f N e z P rep proj lift zero l allI good rank ?_ initial hproj liftOK
  rintro ⟨x,a⟩ ha
  obtain ⟨qs,h⟩ := strata x a ha
  apply wideAllCells F J D cs f N baseEquiv (pointEquiv J e) z P rep qs a
  intro v hv
  rcases h v hv with dim | ⟨ok,lt⟩ | ⟨k,u,cert,b,fs,fits,br,tr,valid,low⟩
  · exact wideZeroReady J D baseEquiv (pointEquiv J e) F cs f N z P rep x v dim
  · exact .lower _ ok lt
  · have yes : proj u (Encodable.encode (b,fs,cert)) = some (b,fs) := by
      rw [decoder]
      exact read_emit _ _ _ _ _ ((currentTest_spec F z P rep (fun a : wideNode J D => a.2.1) diagram trace u b fs cert).mpr ⟨tr,valid⟩)
    apply wideThroughLayers F J D cs f N baseEquiv (pointEquiv J e) z P rep v k fits
    suffices child : Preparation (rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D
        (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep) (geometricRules proj lift)))
        (entryGood (inputDispatch J E D (wideStart J)) good)
        (entryRank (inputDispatch J E D (wideStart J)) rank) (rank ⟨x,a⟩) (.inr u) by
      rcases br with rfl | ⟨l,rfl,pass⟩
      · exact child
      · exact readyLift (Lift19.read21_complete J F cs f N e z P rep x (v.1+k,v.2) l pass) child
    apply readyProjection yes
    · obtain ⟨g,rk⟩ := low b (by simp)
      exact .lower _ g rk
    · intro y hy
      obtain ⟨g,rk⟩ := low y (List.mem_cons_of_mem _ hy)
      exact .lower _ g rk
#print axioms currentFieldCount
end Q473Plus.Effect.FiniteProof
