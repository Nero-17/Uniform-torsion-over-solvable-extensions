import InnerComponent72
import Q473StrataOutsideGood75
import Q473StrataPrefixBaseLE75
import Q473StrataInterfacesSingle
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
theorem innerSelected75 (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (b q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (parent : tabOK ⟨x,n,L,G⟩)
    (s : MvPolynomial (baseIndex x) (F n))
    (same : decodeEquation (layerCoeff F cs f N n) q = rename Sum.inl s)
    [IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      Strat23Support.chartIdeal (L.map (decodeEquation (layerCoeff F cs f N n)))
        (G.map (decodeEquation (layerCoeff F cs f N n))).prod)]
    (nz : Ideal.Quotient.mk (Strat23Support.chartIdeal (L.map (decodeEquation (layerCoeff F cs f N n)))
        (G.map (decodeEquation (layerCoeff F cs f N n))).prod)
      (rename (fun i : baseIndex x => some (Sum.inl i)) s) ≠ 0)
    (outer : tabOK ⟨x,n,q :: L,G⟩)
    (hr : 0 < (tabRank ⟨x,n,L,G⟩).1)
    (live : let A0 := Strat23Support.tableFamily J F cs f N ⟨x,n,L,G⟩
            let C := Strat23Support.tableFamily J F cs f N ⟨x,n,b :: L,q :: G⟩
            ∀ x : C.X, ∃ b ∈ A0.base,
              let F := ↥(Subtype.val ⁻¹' A0.total : Set ↥(A0.π ⁻¹' {b}))
              let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π x}))
              NoetherianSpace F ∧ ∃ U : Set F, IsOpen U ∧
                (∀ A ∈ irreducibleComponents F, (size A0).1.pred ≤ topologicalKrullDim ↥A →
                  (A ∩ U).Nonempty) ∧
                ∃ f : D → ↥(Uᶜ : Set F), IsInducing f) :
    readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,b :: L,G⟩) := by
  let c := layerCoeff F cs f N n
  let es := L.map (decodeEquation c)
  let g := (G.map (decodeEquation c)).prod
  have p : Good (Strat23Support.chartFamily es g) := parent
  have oq : Good (Strat23Support.chartFamily (decodeEquation c q :: es) g) := outer
  have outside : tabOK ⟨x,n,q :: b :: L,G⟩ :=
    chartOutsideGood75 es (decodeEquation c q) (decodeEquation c b) g p
  have sel : decodeEquation c q = rename Sum.inl s := same
  have strict : (size (Strat23Support.chartFamily (decodeEquation c q :: es) g)).2 <
      (size (Strat23Support.chartFamily es g)).2 := by
    rw [sel] at oq ⊢
    exact chart_selected_single_prefix_drop21 es g s nz p oq
  have bd := lt_of_le_of_lt
    (chartInsertBaseLE75 es (decodeEquation c q) (decodeEquation c b) g oq) strict
  exact innerComponent72 (F := F) (J := J) (D := D) (E := E) (cs := cs)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (cross := cross) (x := x) n L G b q parent outside bd hr live

#print axioms innerSelected75
end Q473Plus.Effect.FiniteProof
