import InnerPathActualDimension49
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
local notation "cross50" => (fun a u t => project19Check proj a u t || branches19Check lift a u t)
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
    (liftOK : ∀ a t d b, lift a t = some (d,b) → Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) a d b)

include projectOK liftOK in
theorem innerPathGeometryDimension55 (n : ℕ)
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
    (good42 (.inr ⟨x,n,q :: L,b :: G⟩) →
    Prod.Lex (· < ·) (· < ·) (rank42 (.inr ⟨x,n,q :: L,b :: G⟩)) limit →
    ∀ (base : wideNode J D) (fs : List (wideNode J D)) (t : ℕ),
    proj ⟨x,n,L,q :: b :: G⟩ t = some (base,fs) →
    (∀ w ∈ base :: fs, good42 (.inr w) ∧
      Prod.Lex (· < ·) (· < ·) (rank42 (.inr w)) limit) →
    (∀ y, good42 y → Prod.Lex (· < ·) (· < ·) (rank42 y) limit →
      CanPost (parseCode verify42) y) →
    ∃ ticket : CanPost (parseCode verify42) (.inr ⟨x,n,L,G⟩),
      ∀ k, actual46 ⟨x,n,L,G⟩ k →
        k ≤ postBound (parseCode verify42) (.inr ⟨x,n,L,G⟩) ticket) := by
  intro a U V es gs H hi nb nx W hw sub h O drop seed
  have safe := innerPathGeometrySafe52 (F := F) (J := J) (E := E) (D := D) (f := f) (N := N)
      (proj := proj) (lift := lift) projectOK liftOK
  obtain ⟨s,q,b,inside,hq,hb,finish⟩ := innerPathActualDimension49
    (F := F) (J := J) (D := D) (E := E) (f := f) (N := N) (eB := eB)
    (eX := eX) (z := z) (P := P) (rep := rep) (cross := cross50) (x := x)
    safe n L G atParent root A path m i ok ha eqn dense W hw sub h drop seed
  refine ⟨s,q,b,inside,hq,hb,?_⟩
  intro exterior small base fs t read lower ih
  refine finish exterior small base fs t ?_ lower ih
  exact Bool.or_eq_true_iff.mpr (.inl (by simp [project19Check,read]))

#print axioms innerPathGeometryDimension55
end Q473Plus.Effect.FiniteProof

