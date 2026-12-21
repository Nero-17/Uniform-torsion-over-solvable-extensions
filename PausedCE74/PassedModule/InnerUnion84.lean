import ComponentUnion72
import Q473StrataActualInner
import Q473StrataInterfacesL
import AtlasStrat23FibreDrop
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
local notation "tabOK" => (fun w : wideNode J D => Good (Strat23Support.tableFamily J F cs f N w))
local notation "tabRank" => (fun w : wideNode J D => size (Strat23Support.tableFamily J F cs f N w))
local notation "dispatchT" => (inputDispatch J E D (wideStart J))
local notation "readyT" => Preparation (rootCheck dispatchT (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) cross))
    (entryGood dispatchT tabOK) (entryRank dispatchT tabRank)

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
open Topology TopologicalSpace
theorem innerUnion84 (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (b q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (parent : tabOK ⟨x,n,L,G⟩)
    (outside : tabOK ⟨x,n,q :: b :: L,G⟩)
    (baseDrop : (tabRank ⟨x,n,q :: b :: L,G⟩).2 < (tabRank ⟨x,n,L,G⟩).2)
    (hr : 0 < (tabRank ⟨x,n,L,G⟩).1)
    (live : let A0 := Strat23Support.tableFamily J F cs f N ⟨x,n,L,G⟩
            let C := Strat23Support.tableFamily J F cs f N ⟨x,n,b :: L,q :: G⟩
            ∀ x : C.X, ∃ b ∈ A0.base,
              let F := ↥(Subtype.val ⁻¹' A0.total : Set ↥(A0.π ⁻¹' {b}))
              let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π x}))
              NoetherianSpace F ∧ ∃ (k : ℕ) (V : Fin k → Set F), (∀ i, IsOpen (V i)) ∧
                (∀ A ∈ irreducibleComponents F, (size A0).1.pred ≤ topologicalKrullDim ↥A →
                  ∃ i, (A ∩ V i).Nonempty) ∧
                ∃ g : D → F, IsInducing g ∧ ∀ z i, g z ∉ V i) :
    readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,b :: L,G⟩) := by
  let c := layerCoeff F cs f N n
  have inside : tabOK ⟨x,n,b :: L,q :: G⟩ := by
    have h := Strat23Support.chartActualInnerGood24 (L.map (decodeEquation c))
      (decodeEquation c b) (decodeEquation c q) (G.map (decodeEquation c)).prod parent
    simpa only [Strat23Support.tableFamily,List.map_cons,List.prod_cons,c] using h
  have lex := closedPrefixLex (L.map (decodeEquation c))
    [decodeEquation c q,decodeEquation c b] (G.map (decodeEquation c)).prod
    outside parent baseDrop
  apply wideCut F J D cs f N eB eX z P rep cross (x := x) (n,b :: L,G) q
  · exact .lower _ outside lex
  · exact .lower _ inside (Strat23Support.componentUnionTree72 parent inside hr live)

#print axioms innerUnion84
end Q473Plus.Effect.FiniteProof
