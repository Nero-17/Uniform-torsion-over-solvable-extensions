import Seed26RowsJoin
import AtlasStrat23GenericReady
set_option backward.isDefEq.respectTransparency false
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (batch : ∀ n, (ℕ → F n) → List (CutPlan J D))
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

open Payload.GeometricFamily.Ranked.ChildTags Cardinal
open Strat22
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 5200
namespace Strat26Reachable
variable (x : WidthKey I D) (n : ℕ)
variable (G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))

def Legal (L : List (EquationCode (baseIndex x ⊕ pointIndex J x))) (q : (EquationCode (baseIndex x ⊕ pointIndex J x))) : Prop :=
  let A := L.map (decodeEquation (layerCoeff F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) n))
  IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
    Strat23Support.chartIdeal A (List.prod (List.map (decodeEquation (layerCoeff F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) n)) G))) ∧
  ∃ s : MvPolynomial (baseIndex x) (F n),
    decodeEquation (layerCoeff F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) n) q = MvPolynomial.rename Sum.inl s ∧
    Strat22.chartBaseMap A (List.prod (List.map (decodeEquation (layerCoeff F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) n)) G)) s ≠ 0

inductive CutChain {α : Type} (allowed : List α → α → Prop) (root : List α) : List α → Prop where
  | start : CutChain allowed root root
  | extend {L : List α} {q : α} : CutChain allowed root L →
      allowed L q → CutChain allowed root (q :: L)

include e in
theorem propagate (root : List (EquationCode (baseIndex x ⊕ pointIndex J x))) (initial : Payload.GeometricFamily.FibreAt (Strat23Support.tableFamily J F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) (D := D) (⟨x,n,root,G⟩ : wideNode J D)) ℂ)
    (P : List (EquationCode (baseIndex x ⊕ pointIndex J x)) → Prop) (base : P root)
    (step : ∀ (L : List (EquationCode (baseIndex x ⊕ pointIndex J x))) (q : (EquationCode (baseIndex x ⊕ pointIndex J x))), Legal F J D cs f batch x n G L q →
      Payload.GeometricFamily.FibreAt (Strat23Support.tableFamily J F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) (D := D) (⟨x,n,L,G⟩ : wideNode J D)) ℂ → Payload.GeometricFamily.FibreAt (Strat23Support.tableFamily J F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) (D := D) (⟨x,n,(q :: L),G⟩ : wideNode J D)) ℂ →
      Prod.Lex (· < ·) (· < ·) (size (Strat23Support.tableFamily J F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) (D := D) (⟨x,n,(q :: L),G⟩ : wideNode J D))) (size (Strat23Support.tableFamily J F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) (D := D) (⟨x,n,L,G⟩ : wideNode J D))) →
      P L → P (q :: L))
    {L : List (EquationCode (baseIndex x ⊕ pointIndex J x))} (path : CutChain (Legal F J D cs f batch x n G) root L) :
    Payload.GeometricFamily.FibreAt (Strat23Support.tableFamily J F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) (D := D) (⟨x,n,L,G⟩ : wideNode J D)) ℂ ∧ P L := by
  induction path with
  | start => exact ⟨initial,base⟩
  | @extend L q _ legal ih =>
    let A := L.map (decodeEquation (layerCoeff F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) n))
    let g := (List.prod (List.map (decodeEquation (layerCoeff F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) n)) G))
    obtain ⟨dom,s,code,nz⟩ := legal
    letI : IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      Strat23Support.chartIdeal A g) := dom
    haveI : Finite (baseIndex x) := Finite.of_injective _ (baseEquiv x).injective
    haveI : Finite (pointIndex J x) := Finite.of_injective _ (pointEquiv J e x).injective
    have par : Good (Strat23Support.chartFamily A g) := Strat23Support.chartGood _ _ ih.1
    have child : Good (Strat23Support.chartFamily (MvPolynomial.rename Sum.inl s :: A) g) :=
      Strat23Support.closedConsGood A _ g par (Strat23Support.chartGood _ _)
    have lower := Strat23Support.closedConsLex A _ g child par
      (Strat23Support.chart_support_cons_drop A g s nz par child)
    rw [← code] at lower
    have fibre : Payload.GeometricFamily.FibreAt (Strat23Support.tableFamily J F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) (D := D) (⟨x,n,(q :: L),G⟩ : wideNode J D)) ℂ :=
      Strat23Support.closedConsFibre A (decodeEquation (layerCoeff F cs f (reserve J D F cs f (fun j b => plannedCells J D (batch j b))) n) q) g par
    exact ⟨fibre,step L q ⟨dom,s,code,nz⟩ ih.1 fibre lower ih.2⟩

#print axioms Legal
#print axioms propagate
end Strat26Reachable
end Q473Plus.Effect.FiniteProof


