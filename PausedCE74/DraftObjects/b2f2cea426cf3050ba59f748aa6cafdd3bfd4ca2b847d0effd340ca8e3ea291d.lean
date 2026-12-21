import InnerPath92
import TreeActual72
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open CategoryTheory Topology TopologicalSpace Strat22 Strat23Support

def finiteOpenLiveNative30 {K : Type} [Field K] (G C : GeometricFamily K)
    (p : C.X ⟶ G.B) : Prop :=
  ∀ y : C.X, ∃ u ∈ G.base,
    let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
    let H := ↥(Subtype.val ⁻¹' C.total : Set ↥(p ⁻¹' {p y}))
    NoetherianSpace F ∧ ∃ (k : ℕ) (V : Fin k → Set F), (∀ i, IsOpen (V i)) ∧
      (∀ Z ∈ irreducibleComponents F, (size G).1.pred ≤ topologicalKrullDim ↥Z →
        ∃ i, (Z ∩ V i).Nonempty) ∧
      ∃ g : H → F, IsInducing g ∧ ∀ z i, g z ∉ V i

theorem finiteOpenOfSingleNative30 {K : Type} [Field K] (G C : GeometricFamily K)
    (p : C.X ⟶ G.B) (live : OutFibreNative17 G C p) :
    finiteOpenLiveNative30 G C p := by
  intro y
  obtain ⟨u, hu, noeth, W, op, meet, emb, he⟩ := live y
  refine ⟨u, hu, noeth, 1, fun _ => W, fun _ => op, ?_, Subtype.val ∘ emb,
    IsInducing.subtypeVal.comp he, ?_⟩
  · intro Z hZ large
    exact ⟨0, meet Z hZ large⟩
  · intro v _
    exact (emb v).property

#print axioms finiteOpenOfSingleNative30

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private theorem decodedLiveNative30 {K B T : Type} [Field K]
    (es gs : List (MvPolynomial (B ⊕ T) K)) (b q : MvPolynomial (B ⊕ T) K)
    (hits : HitFibreNative17 (Strat23Support.chartFamily es gs.prod)
        (Strat23Support.chartFamily (b :: es) (q * gs.prod))
        (Strat23Support.chartFamily (b :: es) (q * gs.prod)).π
        (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Strat23Support.chartIdeal es gs.prod)
          (rename some b))).carrier) :
    finiteOpenLiveNative30 (Strat23Support.chartFamily es gs.prod)
      (Strat23Support.chartFamily (b :: es) (q :: gs).prod)
      (Strat23Support.chartFamily (b :: es) (q :: gs).prod).π := by
  obtain ⟨j, ind, sq, avoid⟩ := chartInnerAvoid72 es b q gs.prod
  let U := PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Strat23Support.chartIdeal es gs.prod)
    (rename some b))
  have live := innerFibreLive72 es b q gs.prod
    j ind sq U.carrier U.isOpen (fun y => (avoid y).1) hits
  let onProduct := fun t : MvPolynomial (B ⊕ T) K =>
    let child := Strat23Support.chartFamily (b :: es) t
    finiteOpenLiveNative30 (Strat23Support.chartFamily es gs.prod) child child.π
  have product : (q :: gs).prod = q * gs.prod := by rw [List.prod_cons]
  exact (congrArg onProduct product).mpr
    (finiteOpenOfSingleNative30 (Strat23Support.chartFamily es gs.prod)
      (Strat23Support.chartFamily (b :: es) (q * gs.prod))
      (Strat23Support.chartFamily (b :: es) (q * gs.prod)).π live)

variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {x : WidthKey I D}
open Strat22 Strat23Support
set_option maxHeartbeats 2400000
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
open Topology TopologicalSpace
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 5200000
theorem innerPathHitsNative30 (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    [IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      Strat23Support.chartIdeal (L.map (decodeEquation (layerCoeff F cs f N n)))
        (G.map (decodeEquation (layerCoeff F cs f N n))).prod)]
    {limit : ℕ × ℕ}
    (atParent : limit = entryRank ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => size (Strat23Support.tableFamily J F cs f N w))) (.inr ⟨x,n,L,G⟩))
    (root : Ranked (F n)) (A : ∀ a : Ranked (F n), ∀ j, Option (SeedAtlas a j))
    (path : BranchPath) (m i : ℕ) (ok : atlasTest A (pathFamily root A path) m i = true)
    (ha : AtlasLocal (pathFamily root A path))
    (eqn : (pathFamily root A path).family = Strat23Support.chartFamily (L.map (decodeEquation (layerCoeff F cs f N n))) (G.map (decodeEquation (layerCoeff F cs f N n))).prod)
    (dense : Dense (Strat23Support.chartFamily (L.map (decodeEquation (layerCoeff F cs f N n))) (G.map (decodeEquation (layerCoeff F cs f N n))).prod).base) :
    ∃ s : MvPolynomial (baseIndex x) (F n),
    ∀ (b q : EquationCode (baseIndex x ⊕ pointIndex J x)),
    decodeEquation (layerCoeff F cs f N n) q = rename Sum.inl s →
    (let c := layerCoeff F cs f N n
     let es := L.map (decodeEquation c)
     let g := (G.map (decodeEquation c)).prod
     let mother := Strat23Support.chartFamily es g
     let child := Strat23Support.chartFamily (decodeEquation c b :: es) (decodeEquation c q * g)
     HitFibreNative17 mother child child.π
       (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Strat23Support.chartIdeal es g)
         (rename some (decodeEquation c b)))).carrier) →
    (Preparation (rootCheck ((inputDispatch J E D (wideStart J))) (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) cross))
    (entryGood ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => Good (Strat23Support.tableFamily J F cs f N w)))) (entryRank ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => size (Strat23Support.tableFamily J F cs f N w))))) limit (.inr ⟨x,n,b :: L,G⟩) := by
  obtain ⟨s, ready⟩ := innerPath92 (F := F) (J := J) (D := D) (E := E) (cs := cs)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (cross := cross) (x := x) n L G atParent root A path m i ok ha eqn dense
  refine ⟨s, ?_⟩
  intro b q same hits
  let c := layerCoeff F cs f N n
  exact ready b q same (decodedLiveNative30 (L.map (decodeEquation c))
    (G.map (decodeEquation c)) (decodeEquation c b) (decodeEquation c q) hits)

#print axioms innerPathHitsNative30
end Q473Plus.Effect.FiniteProof
