import BranchPrepared113
import CommonPrepare
import SearchRootBatchCount
import Q473StrataCountTicketNative101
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
    (old : List (wideNode J D × ℕ × wideNode J D))
    (tables : List (List (wideNode J D × ℕ × wideNode J D)))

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
local notation "cross50" => (fun a u t => project19Check (projectionLookup68 rows) a u t || branches19Check (branchLookup80 (branchCommon83 tables.flatten)) a u t)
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
    (valid : ∀ table ∈ tables, ∀ a d b, (a,d,b) ∈ table → Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) a d b)
local notation "inside97" => wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep
local notation "old97" => parseCode (registryVerify75 J D dispatch42 inside97 (branchLookup80 old) rows)
local notation "new97" => parseCode verify42
local notation "recode97" => branchCode97 J D dispatch42 inside97 rows tables.flatten



include validRows in
theorem branchInner114
    (family : I × Fin D → List (wideNode J D × ℕ × wideNode J D))
    (ok : ∀ i a d b, (a,d,b) ∈ family i → Branches19Tables actual46 a d b)
    (step : ∀ i (w : wideNode J D), good42 (Sum.inr w) → Preparation
      (registryVerify75 J D dispatch42 inside97 (branchLookup80 (family i)) rows)
      good42 rank42 (rank42 (Sum.inr w)) (Sum.inr w))
    (initial : ∀ i : I × Fin D, good42 (Sum.inr (wideStart J (inputChoice J E D i)))) :
    ∃ B : ℕ, ∀ (L : Type) [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L],
      Module.finrank (F 0) L ≤ D → ∀ (Y : Type)
      (chart : (Σ i : I, Degree.points {p | p ∈ List.map
        (decodeEquation (PathScalars40.enumerate (F 0))) (E i)} L) → Y),
      Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ B := by
  apply branchPrepared113 (F := F) (J := J) (E := E) (D := D)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (rows := rows) (validRows := validRows) family ok
  · intro i
    exact entryStep dispatch42 (wideRules J D inside97
      (fun a u t => project19Check (projectionLookup68 rows) a u t ||
        branches19Check (branchLookup80 (family i)) a u t))
      (fun w => Good (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))
      (fun w => size (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))
      (step i)
  · rintro ⟨i, j⟩
    exact dispatchInitial J E D (wideStart J)
      (fun w => Good (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))
      initial i j
#print axioms branchInner114
end Q473Plus.Effect.FiniteProof
