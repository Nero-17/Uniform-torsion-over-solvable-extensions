import AtlasStrat23PlainCut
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
theorem plainCutStrata (x : WidthKey I D) (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (surj : Function.Surjective (coeff n))
    (A : List (MvPolynomial (baseIndex x ⊕ pointIndex J x) (F n)))
    (g : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F n))
    (ea : A = L.map (decodeEquation (coeff n))) (eg : g = (G.map (decodeEquation (coeff n))).prod)
    [dom : IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      Strat22.chartIdeal A g)]
    (par : (Strat23Support.chartFamily A g).FibreAt ℂ)
    (dim : letI := supportDomain (chartBaseMap A g).toRingHom
           genericZero (RingHom.kerLift (chartBaseMap A g).toRingHom)) :
    ∃ q : EquationCode (baseIndex x ⊕ pointIndex J x),
      ∀ v ∈ wideCells J D (x := x) [q] (n,L,G),
        (∃ d, wideInsideCheck J D eB eX F cs f N z P rep x v (.leaf d) 0 = true) ∨
        ((Strat23Support.tableFamily J F cs f N (D := D) ⟨x,v⟩).FibreAt ℂ ∧
         Prod.Lex (· < ·) (· < ·) (tabRank ⟨x,v⟩) (tabRank ⟨x,n,L,G⟩)) := by
  haveI : Finite (baseIndex x) := Finite.of_injective _ (eB x).injective
  haveI : Finite (pointIndex J x) := Finite.of_injective _ (eX x).injective
  have parent : Good (Strat23Support.chartFamily A g) := chartGood _ _ par
  obtain ⟨q,_,drop,fin⟩ := plainCut (coeff n) surj (eB x) (eX x) L G A g ea eg parent dim
  have fib := closedConsFibre A (decodeEquation (coeff n) q) g parent
  obtain ⟨d,hit⟩ := wideRestrictedLeafHit J D eB eX F cs f N z P rep x n L G q
    (fin (AlgebraicClosure (F n)))
  subst A
  subst g
  refine ⟨q,?_⟩
  rw [wideCells_oneCut J D (x := x)]
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact Or.inr ⟨fib,drop⟩
  · exact Or.inl ⟨d,hit⟩
#print axioms plainCutStrata
end Q473Plus.Effect.FiniteProof
