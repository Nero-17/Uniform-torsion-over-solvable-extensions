import InnerPathOpenHits39
import SearchExtend19Surj
import SearchExtend19Tower
import PathScalars40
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
theorem innerPathOpenEncoded39 (n : ℕ)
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
    (decodedHit37 (L.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n)))
      (G.map (decodeEquation (layerCoeff F (PathScalars40.scalars F) f N n))) h (rename Sum.inl s) →
    (Preparation (rootCheck ((inputDispatch J E D (wideStart J))) (wideRules J D
    (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) cross))
    (entryGood ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => Good (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w)))) (entryRank ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => size (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))))) limit (.inr ⟨x,n,b :: L,G⟩)) := by
  intro a U V W op ne sub
  obtain ⟨s, contained, nz, ready⟩ := innerPathOpenHits39 (F := F) (J := J) (D := D) (E := E) (cs := PathScalars40.scalars F)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (cross := cross) (x := x) n L G atParent root A path m i ok ha eqn dense W op ne sub
  have onto := layerSurj F (PathScalars40.scalars F) f N (PathScalars40.scalars_surjective F) n
  obtain ⟨q, hq⟩ := encodeEquation (layerCoeff F (PathScalars40.scalars F) f N n) onto
    (rename (Sum.inl : baseIndex x → baseIndex x ⊕ pointIndex J x) s)
  refine ⟨s, q, contained, nz, hq, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := encodeEquation (layerCoeff F (PathScalars40.scalars F) f N n) onto h
  refine ⟨b, hb, ?_⟩
  have step := ready b q hq
  rw [hb, hq] at step
  exact step

#print axioms innerPathOpenEncoded39
end Q473Plus.Effect.FiniteProof
