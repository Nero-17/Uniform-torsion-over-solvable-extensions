import CommonNodeFieldCount
import CommonNodeResult
import CommonDecodedFieldCount
import CommonDecodeData
import CommonCutFieldCount
import CommonCutTrace
import CommonPlannedFieldCount
import CommonPackedRational
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (batch : ∀ n, (ℕ → F n) → List (CutPlan J D))
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
local notation "tables" => (fun n c => plannedCells J D (batch n c))
local notation "N" => reserve J D F cs f tables

open Payload.GeometricFamily.Ranked.ChildTags Cardinal
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 5200
theorem dominantFieldCount {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω]
    [∀ n, Algebra (F n) Ω]
    (solver : Input × ℤ →. Cut) (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (atlas : ∀ n, ℕ → AtlasFieldDisc (F n) Ω solver)
    (source : ∀ a : wideNode J D, ℕ → Option (SourceCut (F a.2.1)))
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : wideNode J D → Prop) (rank : wideNode J D → ℕ × ℕ)
    (strata : ∀ x (a : wideTables J x), good ⟨x,a⟩ →
      ∃ qs, (⟨⟨x,a⟩,qs⟩ : CutPlan J D) ∈ batch a.1 (layerCoeff F cs f N a.1) ∧ ∀ v ∈ wideCells J D (x := x) qs a,
        wideTableZero J D F cs f N x v ∨
        (good ⟨x,v⟩ ∧ Prod.Lex (· < ·) (· < ·) (rank ⟨x,v⟩) (rank ⟨x,a⟩)) ∨
        ∃ k, ∃ u : wideNode J D, 
          (u = ⟨x,v.1+k,v.2⟩ ∨
           ∃ l, (Lift19.out21 J e x (v.1+k,v.2) l).2 = u ∧
             ∀ q ∈ Lift19.tests21 J F cs f N e x (v.1+k,v.2) l,
               holds id q (Empty.elim : Empty → AlgebraicClosure (F (v.1+k)))) ∧
          ∃ i j, ∃ s : SourceCut (F u.2.1), source u i = some s ∧
            (atlas u.2.1 j).dominates s.a s.n ∧
            ∀ t q, nodeResult solver ext large ref refs machine (atlas u.2.1) (source u) t =
              some ⟨s.C.m,.both (patchBase s.C.E) q⟩ → validPlanQuery s.C Ω q →
              ∃ w : DiagramData J F u,
                (⟨w.rank,w.outside⟩ : CutResult (F u.2.1)) = ⟨s.C.m,.both (patchBase s.C.E) q⟩ ∧
                (w.diagram cs f N).tests.Valid w.children.length ∧ good w.first ∧
                (rank w.first).1 ≤ (rank ⟨x,a⟩).1 ∧ (rank w.first).2 < (rank ⟨x,a⟩).2 ∧
                ∀ y ∈ w.children, good y ∧ (rank y).1 < (rank ⟨x,a⟩).1)
    (initial : ∀ x, good (wideStart J (inputChoice J E D x))) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let proj := (
               let data := fun (a : wideNode J D) (t : ℕ × ℕ) => decodeData J F baseEquiv (pointEquiv J e) a t.1
               letI := wideDecidableEq J D
               letI := wideEncodable J D
               Project19.read (currentTest F z P rep (fun a : wideNode J D => a.2.1) (fun a _ _ t => (data a t).diagram cs f N) (matchTrace (fun a t => ((data a t).first,(data a t).children)) (fun a t => agreesCut (data a t).rank (data a t).outside (nodeResult solver ext large ref refs machine (atlas a.2.1) (source a) t.2)))))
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
  refine nodeFieldCount F J E D c cs f batch e z P rep solver machine impl ext large ref refs atlas source zero l allI good rank ?_ initial
  intro x a ha
  obtain ⟨qs,hqs,h⟩ := strata x a ha
  refine ⟨qs,hqs,?_⟩
  intro v hv
  rcases h v hv with hz | hl | ⟨k,u,br,i,j,s,hs,hd,make⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hl)
  obtain ⟨t,q,ok,hq⟩ := nodeResult_hit solver ext large ref refs machine impl (atlas u.2.1) (source u) i j s hs hd
  obtain ⟨w,hw,valid,drop⟩ := make t q ok hq
  exact Or.inr (Or.inr ⟨k,u,w,t,w.first,w.children,br,rfl,ok.trans (congrArg some hw.symm),valid,drop⟩)
#print axioms dominantFieldCount
end Q473Plus.Effect.FiniteProof
