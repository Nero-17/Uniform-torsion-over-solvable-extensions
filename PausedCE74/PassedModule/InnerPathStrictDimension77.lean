import ChartExteriorRank76
import InnerPathExteriorDimension75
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

variable
    (validRows : ∀ a b fs, (a,b,fs) ∈ rows →
      ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (liftOK : ∀ a t d b, lift a t = some (d,b) → Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) a d b)

include validRows liftOK in
theorem innerPathStrictDimension77 (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    [IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      Strat23Support.chartIdeal (L.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n)))
        (G.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))).prod)]
    {limit : ℕ × ℕ}
    (atParent : limit = entryRank ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => size (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))) (.inr ⟨x,n,L,G⟩))
    (root : Ranked (F n)) (A : ∀ a : Ranked (F n), ∀ j, Option (SeedAtlas a j))
    (path : BranchPath) (m i : ℕ) (ok : atlasTest A (pathFamily root A path) m i = true)
    (ha : AtlasLocal (pathFamily root A path))
    (eqn : (pathFamily root A path).family = Strat23Support.chartFamily (L.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))) (G.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))).prod)
    (dense : Dense (Strat23Support.chartFamily (L.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))) (G.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))).prod).base) :
    let a := pathFamily root A path
    let U := inv (a.family.powers.q 0) ⁻¹' (atlasStage A a m i).V 0
    let V := Eq.mp (congrArg (fun H : GeometricFamily (F n) => Set ↥H.B) eqn) U
    let es := L.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))
    let gs := G.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))
    let H := Strat23Support.chartFamily es gs.prod
    ∀ [IsIntegral H.B] [NoetherianSpace ↥H.B] [NoetherianSpace ↥H.X]
      (W : H.B.Opens), genericPoint H.B ∈ W → W.carrier ⊆ V →
    ∀ h : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F n),
    let O := (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Strat23Support.chartIdeal es gs.prod)
          (rename some h))).carrier
    complementDimension38 H O (genericPoint H.B) < (size H).1.pred →
    (∀ Z : Set ↥H.B, IsClosed Z → IsIrreducible Z →
      ∃ U : Set ↥H.B, IsOpen U ∧ (Z ∩ U).Nonempty ∧
        ∀ u ∈ U ∩ Z, ∀ v ∈ U ∩ Z, complementDimension38 H O u = complementDimension38 H O v) →
    ∃ (s : MvPolynomial (baseIndex x) (F n)) (q b : EquationCode (baseIndex x ⊕ pointIndex J x)),
    (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial (baseIndex x) (F n)))) ⊆ W.carrier ∧
    decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n) q = rename Sum.inl s ∧
    decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n) b = h ∧
    (∀ (base : wideNode J D) (fs : List (wideNode J D)),
    (⟨x,n,L,q :: b :: G⟩,base,fs) ∈ rows →
    ∀ (branch : Ranked (F n)) (stage : Stage branch fs.length) (valid : stage.Valid),
    branch.r ≤ limit.1 → branch.d ≤ limit.2 →
    ChartBound (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N base)
      (stage.realizedBranch valid none).val.rank →
    (∀ j : Fin fs.length, ChartBound
      (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N (fs.get j))
      (stage.realizedBranch valid (some j)).val.rank) →
    (∀ y, good42 y → Prod.Lex (· < ·) (· < ·) (rank42 y) limit →
      CanPost (parseCode verify42) y) →
    ∃ ticket : CanPost (parseCode verify42) (.inr ⟨x,n,L,G⟩),
      ∀ k, actual46 ⟨x,n,L,G⟩ k →
        k ≤ postBound (parseCode verify42) (.inr ⟨x,n,L,G⟩) ticket) := by
  intro a U V es gs H int nb nx W gen sub h O dim construct
  obtain ⟨R,hr,le,hits⟩ := uniformDecoded43 es gs h W gen dim construct
  obtain ⟨s,q,inside,nz,hq,encoded⟩ := innerPathBound44
    (F := F) (J := J) (D := D) (E := E) (f := f) (N := N) (eB := eB)
    (eX := eX) (z := z) (P := P) (rep := rep) (cross := cross50) (x := x)
    n L G atParent root A path m i ok ha eqn dense R.carrier R.isOpen
    ⟨genericPoint H.B,hr⟩ (fun _ t => sub (le t))
  obtain ⟨b,hb,finish⟩ := encoded h
  have parent : Good (Strat23Support.chartFamily es gs.prod) := ⟨a,eqn,ha⟩
  let coeff := layerCoeff F (PathScalars40.scalars F) f N n
  have ext : good42 (.inr ⟨x,n,q :: L,b :: G⟩) :=
    chartActualInnerGood24 es (decodeEquation coeff q) (decodeEquation coeff b) gs.prod parent
  have strict : Prod.Lex (· < ·) (· < ·) (rank42 (.inr ⟨x,n,q :: L,b :: G⟩)) limit := by
    rw [atParent]
    change Prod.Lex (· < ·) (· < ·)
      (size (Strat23Support.chartFamily (decodeEquation coeff q :: es) (decodeEquation coeff b * gs.prod)))
      (size (Strat23Support.chartFamily es gs.prod))
    have sel : decodeEquation coeff q = rename Sum.inl s := hq
    rw [sel]
    exact chartExteriorRank76 es gs.prod (decodeEquation coeff b) s nz parent
  refine ⟨s,q,b,(fun _ t => le (inside t)),hq,hb,?_⟩
  intro base fs member branch stage valid ar ad first child ih
  obtain ⟨t,hit⟩ := (projectionLookup68_mem rows ⟨x,n,L,q :: b :: G⟩ base fs).mpr member
  have lower := innerPathAtlasDrop62 J F (PathScalars40.scalars F) f N base fs limit stage valid ar ad first child
  obtain ⟨ticket,bound⟩ := finish (hits s inside) ext strict base fs t
    (Bool.or_eq_true_iff.mpr (.inl (by simp [project19Check,hit]))) lower ih
  have checked := projectionTables68 J F (PathScalars40.scalars F) f N rows validRows
  have projectOK := innerPathProjectTables57 J F (PathScalars40.scalars F) f N
    (projectionLookup68 rows) (fun a t b fs hp => checkedProjection66 (checked a t b fs hp))
  have safe := innerPathGeometrySafe52 (F := F) (J := J) (E := E) (D := D) (f := f) (N := N)
    (proj := projectionLookup68 rows) (lift := lift) projectOK liftOK
  have sound := innerPathActualSafe46 (F := F) (J := J) (E := E) (D := D)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (cross := cross50) safe
  exact ⟨ticket,fun k hk => bound root46 sound k hk⟩

#print axioms innerPathStrictDimension77
end Q473Plus.Effect.FiniteProof
