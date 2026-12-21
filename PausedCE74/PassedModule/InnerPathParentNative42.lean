import ActiveWide68
import InnerPathOpenEncoded39
import CommonWideCut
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
    (cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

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
local notation "verify42" => rootCheck dispatch42 (wideRules J D
  (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) cross)
local notation "good42" => entryGood dispatch42 (fun w : wideNode J D =>
  Good (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))
local notation "rank42" => entryRank dispatch42 (fun w : wideNode J D =>
  size (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))

theorem innerPathParentNative42 (n : ℕ)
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
    ∀ W : Set (PrimeSpectrum (MvPolynomial (baseIndex x) (F n))),
    IsOpen W → W.Nonempty → W ⊆ V →
    ∃ (s : MvPolynomial (baseIndex x) (F n)) (q : EquationCode (baseIndex x ⊕ pointIndex J x)),
    (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial (baseIndex x) (F n)))) ⊆ W ∧
    Ideal.Quotient.mk (Strat23Support.chartIdeal (L.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n)))
        (G.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))).prod)
      (rename (fun j : baseIndex x => some (Sum.inl j)) s) ≠ 0 ∧
    decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n) q = rename Sum.inl s ∧
    ∀ h : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F n),
    ∃ b : EquationCode (baseIndex x ⊕ pointIndex J x),
    decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n) b = h ∧
    (∀ (y : baseIndex x → AlgebraicClosure (F n)) (v : pointIndex J x → AlgebraicClosure (F n)),
      let active := fun t : List (EquationCode (baseIndex x ⊕ pointIndex J x)) =>
        fun u : List (EquationCode (baseIndex x ⊕ pointIndex J x)) =>
          activeWide68 J F (PathScalars40.scalars F) f N x (n,t,u) y v
      let closed := active (q :: b :: L) G
      let inside := active (b :: L) (q :: G)
      let opened := active L (b :: G)
      (active L G ↔ closed ∨ inside ∨ opened) ∧
        ¬ (closed ∧ inside) ∧ ¬ (closed ∧ opened) ∧ ¬ (inside ∧ opened)) ∧
    (decodedHit37 (L.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n)))
      (G.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))) h (rename Sum.inl s) →
    Preparation verify42 good42 rank42 limit (.inr ⟨x,n,L,b :: G⟩) →
    (∀ y, good42 y → Prod.Lex (· < ·) (· < ·) (rank42 y) limit →
      CanPost (parseCode verify42) y) →
    CanPost (parseCode verify42) (.inr ⟨x,n,L,G⟩)) := by
  intro a U V W op ne sub
  obtain ⟨s, q, contained, nz, hq, encoded⟩ := innerPathOpenEncoded39
    (F := F) (J := J) (D := D) (E := E) (f := f) (N := N) (eB := eB)
    (eX := eX) (z := z) (P := P) (rep := rep) (cross := cross) (x := x)
    n L G atParent root A path m i ok ha eqn dense W op ne sub
  refine ⟨s, q, contained, nz, hq, ?_⟩
  intro h
  obtain ⟨b, hb, closed⟩ := encoded h
  refine ⟨b, hb, ?_, ?_⟩
  · exact fun y v => widePartition68 J F (PathScalars40.scalars F) f N x (n,L,G) b q y v
  intro hits opened ih
  have parent := wideCut F J D (PathScalars40.scalars F) f N eB eX z P rep cross
    (x := x) (n,L,G) b (closed hits) opened
  exact Preparation.emit _ _ _ parent ih

#print axioms innerPathParentNative42
end Q473Plus.Effect.FiniteProof
