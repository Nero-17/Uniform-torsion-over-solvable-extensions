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
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))


local notation "tables" => (fun n c => plannedCells J D (batch n c))
local notation "N" => reserve J D F cs f tables

theorem packedFieldCount {C : Type} [Encodable C]
    (data : ∀ a : wideNode J D, C → DiagramData J F a)
    (trace : wideNode J D → C → Bool)
    (receipt : ∀ a t, trace a t = true →
      let w := data a t
      ∃ target exception : Set (Fin w.rank → AlgebraicClosure (F a.2.1)),
        (∀ v : Fin w.rank → F a.2.1,
          algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘ v ∈ target →
          algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘ v ∈ exception) ∧
        (∀ y, holds id w.outside y → y ∈ target ∧ y ∉ exception))
    (decoder : letI := wideDecidableEq J D
               letI := wideEncodable J D
               proj = Project19.read (currentTest F z P rep (fun a : wideNode J D => a.2.1) (fun a _ _ t => (data a t).diagram cs f N) (matchTrace (fun a t => ((data a t).first,(data a t).children)) trace)))
    (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : wideNode J D → Prop) (rank : wideNode J D → ℕ × ℕ)
    (strata : ∀ x (a : wideTables J x), good ⟨x,a⟩ →
      ∃ qs, (⟨⟨x,a⟩,qs⟩ : CutPlan J D) ∈ batch a.1 (layerCoeff F cs f N a.1) ∧ ∀ v ∈ wideCells J D (x := x) qs a,
        wideTableZero J D F cs f N x v ∨
        (good ⟨x,v⟩ ∧ Prod.Lex (· < ·) (· < ·) (rank ⟨x,v⟩) (rank ⟨x,a⟩)) ∨
        ∃ k u cert b fs, 
          (u = ⟨x,v.1+k,v.2⟩ ∨
           ∃ l, (Lift19.out21 J e x (v.1+k,v.2) l).2 = u ∧
             ∀ q ∈ Lift19.tests21 J F cs f N e x (v.1+k,v.2) l,
               holds id q (Empty.elim : Empty → AlgebraicClosure (F (v.1+k)))) ∧
          (b,fs) = ((data u cert).first,(data u cert).children) ∧ trace u cert = true ∧ ((data u cert).diagram cs f N).tests.Valid fs.length ∧
          good b ∧ (rank b).1 ≤ (rank ⟨x,a⟩).1 ∧ (rank b).2 < (rank ⟨x,a⟩).2 ∧
          ∀ y ∈ fs, good y ∧ (rank y).1 < (rank ⟨x,a⟩).1)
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
  refine plannedFieldCount F J E D c cs f batch e z P rep proj
    (fun a _ _ t => (data a t).diagram cs f N)
    (fun a t => ((data a t).first,(data a t).children)) trace ?_ decoder zero l allI good rank strata initial
  intro a b fs t eq tr _ m p
  obtain ⟨hb,hfs⟩ := Prod.mk.inj eq
  subst b
  subst fs
  obtain ⟨Y,Z,hY,hZ⟩ := receipt a t tr
  exact (data a t).rationalInput cs f N m p Y (fun _ : C => Z)
    (fun v => trace a v = true) t tr (fun _ _ => hY) hZ

#print axioms packedFieldCount
end Q473Plus.Effect.FiniteProof
