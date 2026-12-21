import InnerPathParentNative42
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

open Machine
theorem innerPathRetained44 (n : ℕ)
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
    good42 (.inr ⟨x,n,q :: L,b :: G⟩) →
    Prod.Lex (· < ·) (· < ·) (rank42 (.inr ⟨x,n,q :: L,b :: G⟩)) limit →
    ∀ (base : wideNode J D) (fs : List (wideNode J D)) (t : ℕ),
    cross ⟨x,n,L,q :: b :: G⟩ (.project (.inr base) (fs.map Sum.inr)) t = true →
    (∀ w ∈ base :: fs, good42 (.inr w) ∧
      Prod.Lex (· < ·) (· < ·) (rank42 (.inr w)) limit) →
    Preparation verify42 good42 rank42 limit (.inr ⟨x,n,L,G⟩)) := by
  intro a U V W op ne sub
  obtain ⟨s, q, contained, nz, hq, encoded⟩ := innerPathOpenEncoded39
    (F := F) (J := J) (D := D) (E := E) (f := f) (N := N) (eB := eB)
    (eX := eX) (z := z) (P := P) (rep := rep) (cross := cross) (x := x)
    n L G atParent root A path m i ok ha eqn dense W op ne sub
  refine ⟨s, q, contained, nz, hq, ?_⟩
  intro h
  obtain ⟨b, hb, closed⟩ := encoded h
  refine ⟨b, hb, ?_⟩
  intro hits exterior drop base fs t checked lower
  apply wideCut F J D (PathScalars40.scalars F) f N eB eX z P rep cross
    (x := x) (n,L,G) b (closed hits)
  apply wideCut F J D (PathScalars40.scalars F) f N eB eX z P rep cross
    (x := x) (n,L,b :: G) q (.lower _ exterior drop)
  refine Preparation.node _ (.project (.inr base) (fs.map Sum.inr)) t ?_ ?_
  · simp only [rootCheck, wideRules]
    apply Bool.or_eq_true_iff.mpr
    exact Or.inr checked
  · intro y hy
    simp only [plans, List.flatMap_cons, List.flatMap_nil, List.append_nil, Machine.support] at hy
    rcases List.mem_cons.mp hy with h | h
    · subst y
      exact .lower _ (lower base (by simp)).1 (lower base (by simp)).2
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
      rw [List.getElem?_eq_getElem j.isLt] at hj
      simp only [Option.getD_some] at hj
      have mem : y ∈ fs.map (Sum.inr : wideNode J D → ℕ ⊕ wideNode J D) :=
        by rw [← hj]; exact List.getElem_mem j.isLt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
      obtain ⟨ok, lt⟩ := lower w (List.mem_cons_of_mem _ hw)
      exact .lower _ ok lt

#print axioms innerPathRetained44
end Q473Plus.Effect.FiniteProof
