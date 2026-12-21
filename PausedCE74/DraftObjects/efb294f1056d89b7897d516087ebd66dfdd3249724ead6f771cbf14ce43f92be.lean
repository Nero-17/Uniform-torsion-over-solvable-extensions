import BranchUniform105
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : â„• â†’ Type) [âˆ€ n, Field (F n)] [âˆ€ n, NumberField (F n)] [âˆ€ n, Encodable (F n)] [âˆ€ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I â†’ Type) [âˆ€ i, Finite (J i)] [âˆ€ i, DecidableEq (J i)]
    (E : âˆ€ i, List (EquationCode (J i))) (D : â„•) (c : â„• â†’ F 0)
    [âˆ€ i, Encodable (J i)] (f : âˆ€ n, F n â†’+* F (n+1)) (N : â„• â†’ â„•)
    {p r : WidthKey I D â†’ â„•}
    (eB : âˆ€ x : WidthKey I D, baseIndex x â‰ƒ Fin (p x))
    (eX : âˆ€ x : WidthKey I D, pointIndex J x â‰ƒ Fin (r x))
    (z : âˆ€ n, F n) (P : â„• â†’ Coeff) (rep : âˆ€ n, Payload.Represents (P n) (z n))
    (rows : List (wideNode J D Ã— wideNode J D Ã— List (wideNode J D)))
    (old : List (wideNode J D Ã— â„• Ã— wideNode J D))
    (tables : List (List (wideNode J D Ã— â„• Ã— wideNode J D)))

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
    (validRows : âˆ€ a b fs, (a,b,fs) âˆˆ rows â†’
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (valid : âˆ€ table âˆˆ tables, âˆ€ a d b, (a,d,b) âˆˆ table â†’ Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) a d b)
local notation "inside97" => wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep
local notation "old97" => parseCode (registryVerify75 J D dispatch42 inside97 (branchLookup80 old) rows)
local notation "new97" => parseCode verify42
local notation "recode97" => branchCode97 J D dispatch42 inside97 rows tables.flatten



include validRows in
theorem branchFamily106 {ι : Type} [Fintype ι]
    (family : ι → List (wideNode J D × ℕ × wideNode J D))
    (ok : ∀ i a d b, (a,d,b) ∈ family i → Branches19Tables actual46 a d b)
    (w : ι → ℕ ⊕ wideNode J D)
    (h : ∀ i, CanPost (parseCode (registryVerify75 J D dispatch42 inside97
      (branchLookup80 (family i)) rows)) (w i)) :
    ∃ tables : List (List (wideNode J D × ℕ × wideNode J D)), ∃ B : ℕ,
      ∀ i, CanPost (parseCode (rootCheck dispatch42 (wideRules J D inside97
        (fun a u t => project19Check (projectionLookup68 rows) a u t ||
          branches19Check (branchLookup80 (branchCommon83 tables.flatten)) a u t)))) (w i) ∧
        ∀ k, root46 (w i) k → k ≤ B := by
  classical
  let ts := Finset.univ.toList.map family
  have mem : ∀ i, family i ∈ ts := by
    intro i
    exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  have sound : ∀ t ∈ ts, ∀ a d b, (a,d,b) ∈ t → Branches19Tables actual46 a d b := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact ok i
  obtain ⟨B, hb⟩ := branchUniform105 (F := F) (J := J) (E := E) (D := D)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (rows := rows) (tables := ts) (validRows := validRows) (valid := sound) family mem w h
  refine ⟨ts, B, ?_⟩
  intro i
  obtain ⟨posted, _, _, _, small, bound⟩ := hb i
  exact ⟨posted, fun k hk => (bound k hk).trans small⟩
#print axioms branchFamily106
end Q473Plus.Effect.FiniteProof
