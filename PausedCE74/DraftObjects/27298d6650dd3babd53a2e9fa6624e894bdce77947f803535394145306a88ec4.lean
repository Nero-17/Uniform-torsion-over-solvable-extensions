import InnerSelectedUnion89
import Lift72
import EmptyChart91
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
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
theorem innerPath92 (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    [IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      chartIdeal (L.map (decodeEquation (layerCoeff F cs f N n)))
        (G.map (decodeEquation (layerCoeff F cs f N n))).prod)]
    {limit : ℕ × ℕ}
    (atParent : limit = entryRank ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => size (Strat23Support.tableFamily J F cs f N w))) (.inr ⟨x,n,L,G⟩))
    (root : Ranked (F n)) (A : ∀ a : Ranked (F n), ∀ j, Option (SeedAtlas a j))
    (path : BranchPath) (m i : ℕ) (ok : atlasTest A (pathFamily root A path) m i = true)
    (ha : AtlasLocal (pathFamily root A path))
    (eqn : (pathFamily root A path).family = chartFamily (L.map (decodeEquation (layerCoeff F cs f N n))) (G.map (decodeEquation (layerCoeff F cs f N n))).prod)
    (dense : Dense (chartFamily (L.map (decodeEquation (layerCoeff F cs f N n))) (G.map (decodeEquation (layerCoeff F cs f N n))).prod).base) :
    ∃ s : MvPolynomial (baseIndex x) (F n),
    ∀ (b q : EquationCode (baseIndex x ⊕ pointIndex J x)),
    decodeEquation (layerCoeff F cs f N n) q = rename Sum.inl s →
    (
            let A0 := Strat23Support.tableFamily J F cs f N ⟨x,n,L,G⟩
            let C := Strat23Support.tableFamily J F cs f N ⟨x,n,b :: L,q :: G⟩
            ∀ x : C.X, ∃ b ∈ A0.base,
              let F := ↥(Subtype.val ⁻¹' A0.total : Set ↥(A0.π ⁻¹' {b}))
              let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π x}))
              NoetherianSpace F ∧ ∃ (k : ℕ) (V : Fin k → Set F), (∀ i, IsOpen (V i)) ∧
                (∀ A ∈ irreducibleComponents F, (size A0).1.pred ≤ topologicalKrullDim ↥A →
                  ∃ i, (A ∩ V i).Nonempty) ∧
                ∃ g : D → F, IsInducing g ∧ ∀ z i, g z ∉ V i) →
    (Preparation (rootCheck ((inputDispatch J E D (wideStart J))) (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) cross))
    (entryGood ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => Good (Strat23Support.tableFamily J F cs f N w)))) (entryRank ((inputDispatch J E D (wideStart J))) ((fun w : wideNode J D => size (Strat23Support.tableFamily J F cs f N w))))) limit (.inr ⟨x,n,b :: L,G⟩) := by
  let es := L.map (decodeEquation (layerCoeff F cs f N n))
  let g := (G.map (decodeEquation (layerCoeff F cs f N n))).prod
  obtain ⟨η,s,nz,_,_,outer,_⟩ := testedPathComponentRanks72 es g root A path m i ok ha eqn dense
  obtain ⟨child,ce,ch⟩ := outer
  have pos := (chartParentPositive91 es g (pathFamily root A path) ha eqn η).1
  refine ⟨s,?_⟩
  intro b q same live
  exact innerSelectedUnion89 (F := F) (J := J) (D := D) (E := E) (cs := cs)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (cross := cross) (x := x) n L G b q ⟨pathFamily root A path,eqn,ha⟩ s same nz
    ⟨child.val,ce,ch⟩ atParent pos live

#print axioms innerPath92
end Q473Plus.Effect.FiniteProof
