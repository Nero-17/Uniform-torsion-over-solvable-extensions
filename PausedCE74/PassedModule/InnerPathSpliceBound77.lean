import InnerPathSplice77
import InnerPathParseAppend75
import InnerPathPostAppend75
import InnerPathReplay68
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

theorem innerPathSpliceBound77
    (validRows : ∀ a b fs, (a,b,fs) ∈ rows →
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (validExtra : ∀ a b fs, (a,b,fs) ∈ extra →
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (liftOK : ∀ a t d b, lift a t = some (d,b) → Branches19Tables actual46 a d b)
    (w : ℕ ⊕ wideNode J D) (can : CanPost (parseCode verify42) w)
    (tickets : List (List ℕ)) :
    let old := (postTicket (parseCode verify42) w can).val
    let replay := old.filter (fun j => (parseCode verify42 j).isSome) ++ tickets.flatten
    let result := post (parseCode nextVerify75) replay []
    CanPost (parseCode nextVerify75) w ∧
    (w,postBound (parseCode verify42) w can) ∈ result ∧
    (∀ k, root46 w k → k ≤ postBound (parseCode verify42) w can) ∧
    (∀ t ∈ tickets, ∀ y, y ∈ (post (parseCode nextVerify75) t []).map Prod.fst →
      y ∈ result.map Prod.fst ∧ ∀ k, root46 y k → k ≤ value y result) := by
  intro old replay result
  have transfer : ∀ i out, parseCode verify42 i = some out → parseCode nextVerify75 i = some out :=
    registryParseAppend75 J D dispatch42
      (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) lift rows extra
  have all : ∀ a b fs, (a,b,fs) ∈ rows ++ extra →
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs := by
    intro a b fs mem
    exact (List.mem_append.mp mem).elim (validRows a b fs) (validExtra a b fs)
  have safe : ∀ a u t, nextVerify75 a u t = true → ∀ k, root46 a k → sampleCheck root46 k u := by
    apply innerPathActualSafe46 (F := F) (J := J) (E := E) (D := D)
      (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
      (cross := nextCross75)
    intro a u t h k hk
    rcases Bool.or_eq_true_iff.mp h with proj | branch
    · exact innerPathReplaySafe68 F J E D f N (rows ++ extra) all a u t proj k hk
    · exact branches19WideSafe
        (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i))
        D actual46 lift liftOK a u t branch k hk
  have oldHit : (w,postBound (parseCode verify42) w can) ∈ result :=
    postOldRow77 transfer old tickets (w,postBound (parseCode verify42) w can)
      (value_mem w (post (parseCode verify42) old []) (postTicket (parseCode verify42) w can).property)
  have sound : ∀ row ∈ result, ∀ k, root46 row.1 k → k ≤ row.2 :=
    post_sound (parseCode nextVerify75) root46 (parse_local nextVerify75 _ safe)
      replay [] (by simp)
  refine ⟨canPostAppend75 transfer w can,oldHit,sound _ oldHit,?_⟩
  intro t ht y hy
  have hit : y ∈ result.map Prod.fst := (postSplice77 transfer old tickets).2 t ht hy
  exact ⟨hit,sound (y,value y result) (value_mem y result hit)⟩

#print axioms innerPathSpliceBound77
end Q473Plus.Effect.FiniteProof
