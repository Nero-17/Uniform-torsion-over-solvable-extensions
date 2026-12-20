import TowerEnd24MarkedCount
import Q473.Variety.Open
import Q473.Variety.Exact
import ExactJoinTerminal19PowerPoints
import TowerEnd24FourthCount
import MetricActualGroundDegree
import TowerEnd24Stabilizer
import TowerEnd24Fixed
import TowerEnd24Count
import MetricFixedClassCount
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables
open CategoryTheory AlgebraicGeometry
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

set_option maxHeartbeats 3600000
theorem tower24_large_level_count
    (analytic : GeometricUniformisation) (u m0 d : ℕ) (large : 48*m0 < 3^u) (budget : d*((((3:ℕ)^u)^(2*m0))^((3^u)^(2*m0))) ≤ D)
    (result : ∀ a : wideNode J D, ℕ → Option (CutResult (F a.2.1)))
    (safe : ∀ a t j (p : Query (F a.2.1) (Fin j)), result a t = some ⟨j,p⟩ →
      ∀ v : Fin j → F a.2.1,
        ¬ holds id p (algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘ v))
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : wideNode J D → Prop) (rank : wideNode J D → ℕ × ℕ)
    (strata : ∀ x (a : wideTables J x), good ⟨x,a⟩ →
      ∃ qs, (⟨⟨x,a⟩,qs⟩ : CutPlan J D) ∈ batch a.1 (layerCoeff F cs f N a.1) ∧ ∀ v ∈ wideCells J D (x := x) qs a,
        wideTableZero J D F cs f N x v ∨
        (good ⟨x,v⟩ ∧ Prod.Lex (· < ·) (· < ·) (rank ⟨x,v⟩) (rank ⟨x,a⟩)) ∨
        ∃ k u, ∃ w : DiagramData J F u, ∃ cert b fs, 
          (u = ⟨x,v.1+k,v.2⟩ ∨
           ∃ l, (Lift19.out21 J e x (v.1+k,v.2) l).2 = u ∧
             ∀ q ∈ Lift19.tests21 J F cs f N e x (v.1+k,v.2) l,
               holds id q (Empty.elim : Empty → AlgebraicClosure (F (v.1+k)))) ∧
          (b,fs) = (w.first,w.children) ∧ result u cert = some ⟨w.rank,w.outside⟩ ∧ (w.diagram cs f N).tests.Valid fs.length ∧
          good b ∧ (rank b).1 ≤ (rank ⟨x,a⟩).1 ∧ (rank b).2 < (rank ⟨x,a⟩).2 ∧
          ∀ y ∈ fs, good y ∧ (rank y).1 < (rank ⟨x,a⟩).1)
    {Y : Scheme.{0}} (q : Y ⟶ Spec (.of (F 0))) (H : FineHilbertRepresentation q)
    (atlas : ∀ (L : Type) [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L],
      Module.finrank (F 0) L ≤ D →
      ∃ chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → markedPoints q L,
        Function.Surjective chart)
    (initial : ∀ x, good (wideStart J (inputChoice J E D x))) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let proj := (
               let data := fun (a : wideNode J D) (t : ℕ × ℕ) => decodeData J F baseEquiv (pointEquiv J e) a t.1
               letI := wideDecidableEq J D
               letI := wideEncodable J D
               Project19.read (currentTest F z P rep (fun a : wideNode J D => a.2.1) (fun a _ _ t => (data a t).diagram cs f N) (matchTrace (fun a t => ((data a t).first,(data a t).children)) (fun a t => agreesCut (data a t).rank (data a t).outside (result a t.2)))))
    let roots := (labels l D).map (Sum.inl : ℕ → ℕ ⊕ wideNode J D)
    let verify := rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep) (geometricRules proj (Lift19.read21 J F cs f N e z P rep (D := D))))
    let run := fun n => post (parseCode verify) ((Encodable.decode (α := List ℕ) n).getD []) []
    ∃ n, 12*(4*m0) < 3^u ∧ (∀ x ∈ roots, x ∈ (run n).map Prod.fst) ∧
      (∀ k < n, ¬ (∀ x ∈ roots, x ∈ (run k).map Prod.fst)) ∧
      ∀ {K : Type} [Field K] [NumberField K] (X : AbelianVariety K)
        (B : BinaryProduct X X) (P4 : BinaryProduct B.variety B.variety)
        (dim : X.dim = m0)
        {R Z G T : Type} [Ring R] [StarRing R] [AddCommGroup T]
        (identify : R ≃+* ↥(geometricEndRing P4.variety))
        (pol : P4.variety.Points ≃+ T) (dual : R → T → T)
        (b : Z → R) (m : Z → G → P4.variety.Points)
        (ros : ∀ f x, pol ((identify (star f)).val x) = dual f (pol x)),


        Module.finrank ℚ K ≤ d →
        MetricFixedClassification P4.variety ((3 : ℕ)^u) H
          (Quotient (metricGroundSetoid P4.variety identify pol dual
            (metricLevelStabilizer P4.variety ((3 : ℕ)^u)) b m ros)) →
        Finite (Quotient (metricMarkedSetoid P4.variety identify pol dual b m ros)) ∧
        Nat.card (Quotient (metricMarkedSetoid P4.variety identify pol dual b m ros)) ≤
          batchProgramBound (batchRoot (I := I) Sum.inl D) D (run n) := by
  letI := wideDecidableEq J D
  letI := wideEncodable J D
  obtain ⟨n, hit, least, count⟩ := tower24_marked_count F J E D c cs f batch e z P rep
    result safe zero l allI good rank strata q H atlas initial
  refine ⟨n, by omega, hit, least, ?_⟩
  intro K _ _ X B P4 dim R Z G T _ _ _ identify pol dual b m ros small classify
  obtain ⟨ι,eX,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 X
  have equiv := (X.divisionEquiv ι eX ((3 : ℕ)^u) (by positivity)).toEquiv
  have cont := fun x : ↥(division X.Points ((3 : ℕ)^u)) => X.point_stabilizer_isOpen x.val
  rw [dim] at equiv
  exact count X B P4 ((3 : ℕ)^u) d (2*m0) identify pol dual b m ros budget equiv small cont classify

#print axioms tower24_large_level_count
end Q473Plus.Effect.FiniteProof

