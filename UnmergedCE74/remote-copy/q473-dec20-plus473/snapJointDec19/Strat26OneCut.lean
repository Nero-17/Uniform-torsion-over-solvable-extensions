import CommonChartGood
import AtlasStrat23SameCut
import AtlasStrat23ReadyTable
import AtlasStrat23ConsGood
import AtlasStrat23LeafHit
import AtlasStrat23OneCut
import AtlasStrat23Support
import CommonBranchStrata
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

local notation "coeff" => layerCoeff F cs f N
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
theorem strat26BaseCutReady (x : WidthKey I D) (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (s : MvPolynomial (baseIndex x) (F n))
    (A : List (MvPolynomial (baseIndex x ⊕ pointIndex J x) (F n)))
    (g : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F n))
    (ea : A = L.map (decodeEquation (coeff n))) (eg : g = (G.map (decodeEquation (coeff n))).prod)
    [dom : IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      Strat22.chartIdeal A g)]
    (par : Good (Strat23Support.chartFamily A g))
    (code : decodeEquation (coeff n) q = rename Sum.inl s)
    (nz : chartBaseMap A g s ≠ 0)
    (opened : readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,L,q :: G⟩)) :
    readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,L,G⟩) := by
  haveI : Finite (baseIndex x) := Finite.of_injective _ (eB x).injective
  haveI : Finite (pointIndex J x) := Finite.of_injective _ (eX x).injective
  have child : Good (Strat23Support.chartFamily (rename Sum.inl s :: A) g) :=
    closedConsGood A _ g par (chartGood _ _)
  letI : IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      Strat23Support.chartIdeal A g) := dom
  have lower := closedConsLex A _ g child par (chart_support_cons_drop A g s nz par child)
  rw [← code] at child lower
  subst A
  subst g
  apply wideCut F J D cs f N eB eX z P rep cross (x := x) (n,L,G) q
  · exact .lower _ child lower
  · exact opened

#print axioms strat26BaseCutReady
end Q473Plus.Effect.FiniteProof
