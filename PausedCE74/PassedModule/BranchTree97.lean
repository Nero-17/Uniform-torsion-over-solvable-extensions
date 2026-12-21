import BranchRecode97
import PostRecode97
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
    (old targets : List (wideNode J D × ℕ × wideNode J D))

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
local notation "cross50" => (fun a u t => project19Check (projectionLookup68 rows) a u t || branches19Check (branchLookup80 (branchCommon83 targets)) a u t)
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

variable
    (validRows : ∀ a b fs, (a,b,fs) ∈ rows →
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (source : ∀ a d b, (a,d,b) ∈ targets → ∃ table : List (wideNode J D × ℕ × wideNode J D),
      (∀ y e c, (y,e,c) ∈ table → Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) y e c) ∧
      ∃ t, branches19Check (branchLookup80 table) a (.branches d (.inr b)) t = true)


local notation "inside97" => wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep
local notation "old97" => parseCode (registryVerify75 J D dispatch42 inside97 (branchLookup80 old) rows)
local notation "new97" => parseCode verify42
local notation "recode97" => branchCode97 J D dispatch42 inside97 rows targets

include validRows source in
theorem branchTree97 (sub : old ⊆ targets) (w : ℕ ⊕ wideNode J D) (h : CanPost old97 w) :
    CanPost new97 w ∧
    (w,postBound old97 w h) ∈ post new97 (recodePost97 old97 recode97 (postTicket old97 w h).val) [] ∧
    ∀ k, root46 w k → k ≤ postBound old97 w h := by
  have transfer : ∀ j out, old97 j = some out → new97 (recode97 j) = some out :=
    branchRecode97 J D dispatch42 inside97 rows old targets sub
  have hit := ticketRecode97 recode97 transfer w h
  refine ⟨canPostRecode97 recode97 transfer w h,hit,?_⟩
  have safe : ∀ a u t, verify42 a u t = true → ∀ k, root46 a k → sampleCheck root46 k u := by
    apply innerPathActualSafe46 (F := F) (J := J) (E := E) (D := D)
      (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
      (cross := cross50)
    intro a u t ok k hk
    rcases Bool.or_eq_true_iff.mp ok with proj | branch
    · exact innerPathReplaySafe68 F J E D f N rows validRows a u t proj k hk
    · exact branches19WideSafe
        (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i))
        D actual46 (branchLookup80 (branchCommon83 targets))
        (branchTables80 actual46 _ (branchCommonValid83 actual46 targets source))
        a u t branch k hk
  exact post_sound new97 root46 (parse_local verify42 _ safe)
    (recodePost97 old97 recode97 (postTicket old97 w h).val) [] (by simp)
    (w,postBound old97 w h) hit

#print axioms branchTree97
end Q473Plus.Effect.FiniteProof
