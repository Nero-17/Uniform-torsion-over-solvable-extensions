import BranchRoot108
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
theorem branchFibres109 {ι : Type} [Fintype ι]
    (family : ι → List (wideNode J D × ℕ × wideNode J D))
    (ok : ∀ i a d b, (a,d,b) ∈ family i → Branches19Tables actual46 a d b)
    (labelOf : ι → ℕ) (a : ι → Ranked (F 0))
    (root : ∀ i, rootFamily (fun j => {p | p ∈ List.map
      (decodeEquation (PathScalars40.enumerate (F 0))) (E j)}) D (labelOf i) = some (a i))
    (h : ∀ i, CanPost (parseCode (registryVerify75 J D dispatch42 inside97
      (branchLookup80 (family i)) rows)) (Sum.inl (labelOf i)))
    :
    ∃ tables : List (List (wideNode J D × ℕ × wideNode J D)), ∃ B : ℕ,
      ∀ i, CanPost (parseCode (rootCheck dispatch42 (wideRules J D inside97
        (fun a u t => project19Check (projectionLookup68 rows) a u t ||
          branches19Check (branchLookup80 (branchCommon83 tables.flatten)) a u t)))) (Sum.inl (labelOf i)) ∧
        ∀ b, (a i).family.valid b → Finite ((a i).family.points b) ∧ Nat.card ((a i).family.points b) ≤ B ∧
        ∀ l : ℕ, Nat.card (Fin l → (a i).family.points b) ≤ B ^ l := by
  obtain ⟨ts, B, hb⟩ := branchFamily106 (F := F) (J := J) (E := E) (D := D)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (rows := rows) (validRows := validRows) family ok (fun i => Sum.inl (labelOf i)) h
  refine ⟨ts, B, ?_⟩
  intro i
  obtain ⟨posted, bound⟩ := hb i
  refine ⟨posted, ?_⟩
  intro b valid
  have small : ∀ k, (a i).family.occurs k → k ≤ B := fun k hk =>
    bound k (nativeRootSame
      (fun j => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E j))
      D actual46 (labelOf i) (a i) (root i) k hk)
  obtain ⟨hf, hc⟩ := countTicketNative101 (O := (a i).family.points b)
    (a i).family.occurs (fun n : ℕ => n) B small (fun _ emb => ⟨b, valid, ⟨emb⟩⟩)
  refine ⟨hf, hc, ?_⟩
  intro l
  letI := Fintype.ofFinite ((a i).family.points b)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card] at hc
  exact Nat.pow_le_pow_left hc l
#print axioms branchFibres109
end Q473Plus.Effect.FiniteProof
