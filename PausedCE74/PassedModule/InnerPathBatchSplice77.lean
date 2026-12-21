import SearchProgramHalt
import InnerPathSpliceBound77
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (rows : List (wideNode J D × wideNode J D × List (wideNode J D)))
    (extra : List (wideNode J D × wideNode J D × List (wideNode J D)))
    (lift : wideNode J D → ℕ → Option (ℕ × wideNode J D))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {x : WidthKey I D}
open Strat22 Strat23Support

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
open Topology TopologicalSpace
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 2200000
open CategoryTheory
local notation "dispatch42" => inputDispatch J E D (wideStart J)
local notation "cross50" => (fun a u t => project19Check (projectionLookup68 rows) a u t || branches19Check lift a u t)
local notation "verify42" => rootCheck dispatch42 (wideRules J D
  (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) cross50)
local notation "good42" => entryGood dispatch42 (fun w : wideNode J D =>
  Good (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))
local notation "rank42" => entryRank dispatch42 (fun w : wideNode J D =>
  size (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))

open Machine
local notation "actual46" => wideOccurs J F (PathScalars40.scalars F) f N
local notation "root46" => nativeRootOccurs
  (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i)) D actual46

open AlgebraicGeometry


local notation "nextCross75" => (fun a u t =>
  project19Check (projectionLookup68 (rows ++ extra)) a u t || branches19Check lift a u t)
local notation "nextVerify75" => rootCheck dispatch42 (wideRules J D
  (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) nextCross75)

theorem innerPathBatchSplice77
    (validRows : ∀ a b fs, (a,b,fs) ∈ rows →
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (validExtra : ∀ a b fs, (a,b,fs) ∈ extra →
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (liftOK : ∀ a t d b, lift a t = some (d,b) → Branches19Tables actual46 a d b)
    (w : ℕ ⊕ wideNode J D) (can : CanPost (parseCode verify42) w)
    (targets : List (ℕ ⊕ wideNode J D))
    (ready : ∀ y ∈ targets, CanPost (parseCode nextVerify75) y) :
    let old := (postTicket (parseCode verify42) w can).val
    let batch := (postBatchTicket (parseCode nextVerify75) targets ready []).val
    let replay := old.filter (fun j => (parseCode verify42 j).isSome) ++ batch
    let result := post (parseCode nextVerify75) replay []
    (w,postBound (parseCode verify42) w can) ∈ result ∧
    (∀ k, root46 w k → k ≤ postBound (parseCode verify42) w can) ∧
    (∀ y ∈ targets, y ∈ result.map Prod.fst ∧ ∀ k, root46 y k → k ≤ value y result) := by
  intro old batch replay result
  obtain ⟨_,oldHit,bound,transfer⟩ := innerPathSpliceBound77
    (F := F) (J := J) (E := E) (D := D) (f := f) (N := N)
    (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (rows := rows) (extra := extra) (lift := lift)
    validRows validExtra liftOK w can [batch]
  have flatten : [batch].flatten = batch := by simp
  rw [flatten] at oldHit transfer
  refine ⟨oldHit,bound,?_⟩
  intro y hy
  exact transfer batch List.mem_cons_self y
    ((postBatchTicket (parseCode nextVerify75) targets ready []).property y hy)

#print axioms innerPathBatchSplice77
end Q473Plus.Effect.FiniteProof
