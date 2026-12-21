import BranchLookup80
import InnerPathGeometry52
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
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))
    (rows : List (wideNode J D × ℕ × wideNode J D))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {x : WidthKey I D}
open Strat22 Strat23Support

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
open Topology TopologicalSpace
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 750000
open CategoryTheory
local notation "dispatch42" => inputDispatch J E D (wideStart J)
local notation "cross50" => (fun a u t => project19Check proj a u t || branches19Check (branchLookup80 rows) a u t)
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
    (projectOK : ∀ a t b fs, proj a t = some (b,fs) →
      ∃ n : ℕ, ∃ H : GeometricFamily (F n), ∃ V : ∀ i, Set ↥(H.powers.W i),
        (∀ m, 0 < m → (wideOccurs J F (PathScalars40.scalars F) f N) a m → H.occurs m) ∧
        (∀ m, 0 < m → (H.powers.basePart V).occurs m → (wideOccurs J F (PathScalars40.scalars F) f N) b m) ∧
        (∀ i, i < fs.length → ∀ m, 0 < m →
          (H.powers.fibrePart V i).occurs m → (wideOccurs J F (PathScalars40.scalars F) f N) (fs[i]?.getD b) m) ∧
        (∀ z : Spec (CommRingCat.of (F n)) ⟶ H.powers.W fs.length,
          z ≫ H.powers.q fs.length ≫ H.t = 𝟙 _ →
          z (IsLocalRing.closedPoint (F n)) ∉ V fs.length))

theorem branchTables80 {α : Type} [DecidableEq α] (occ : α → ℕ → Prop)
    (table : List (α × ℕ × α))
    (valid : ∀ a d b, (a,d,b) ∈ table → Branches19Tables occ a d b)
    (a : α) (t d : ℕ) (b : α) (hit : branchLookup80 table a t = some (d,b)) :
    Branches19Tables occ a d b := by
  have lt := branchLookup80_lt table a t d b hit
  have row := (branchLookup80_iff table a t d b).mp hit
  rw [List.getElem?_eq_getElem lt] at row
  exact valid a d b (List.mem_iff_get.mpr ⟨⟨t,lt⟩,Option.some.inj row⟩)

include projectOK in
theorem branchGeometrySafe80
    (valid : ∀ a d b, (a,d,b) ∈ rows → Branches19Tables actual46 a d b)
    (a : wideNode J D) (u : Instruction (ℕ ⊕ wideNode J D)) (t : ℕ)
    (h : cross50 a u t = true) (m : ℕ) (hm : actual46 a m) :
    sampleCheck root46 m u := by
  exact innerPathGeometrySafe52 (F := F) (J := J) (E := E) (D := D)
    (f := f) (N := N) (proj := proj) (lift := branchLookup80 rows)
    projectOK (branchTables80 actual46 rows valid) a u t h m hm

#print axioms branchTables80
#print axioms branchGeometrySafe80
end Q473Plus.Effect.FiniteProof
