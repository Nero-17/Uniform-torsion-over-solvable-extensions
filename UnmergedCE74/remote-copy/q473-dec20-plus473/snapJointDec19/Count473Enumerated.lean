import Strat26Reachable
import AtlasStrat23GenericReady
import CommonChartGood
import AtlasStrat23SameCut
import AtlasStrat23ReadyTable
import AtlasStrat23ConsGood
import AtlasStrat23LeafHit
import AtlasStrat23OneCut
import AtlasStrat23Support
import CommonBranchStrata
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
namespace Count473
variable (K : Type) [Field K] [Encodable K]
def enumerate (n : ℕ) : K := (Encodable.decode (α := K) n).getD 0
theorem enumerate_surjective : Function.Surjective (enumerate K) := by
  intro x
  refine ⟨Encodable.encode x, ?_⟩
  simp [enumerate]
def scalars (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)] :
    ∀ n, ℕ → F n
  | 0 => Extend19.scalarValue (enumerate (F 0))
  | n+1 => enumerate (F (n+1))
theorem scalars_surjective (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Encodable (F n)] :
    ∀ n, Function.Surjective (scalars F n) := by
  intro n
  cases n with
  | zero =>
    intro x
    obtain ⟨j,hj⟩ := enumerate_surjective (F 0) x
    refine ⟨scalarAtom j, ?_⟩
    simp only [scalars,Extend19.scalarValue,scalarAtom,readScalar_encode]
    simp [hj]
  | succ n => exact enumerate_surjective (F (n+1))
end Count473

variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (f : ∀ n, F n →+* F (n+1)) (batch : ∀ n, (ℕ → F n) → List (CutPlan J D))
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {x : WidthKey I D}
open Project19 Atlas Atlas.Query Strat22 Strat23Support Strat26Reachable

variable {t : I → ℕ} (e : ∀ i, J i ≃ Fin (t i))
local notation "cs" => (Count473.scalars F)
local notation "N" => (reserve J D F cs f (fun j b => plannedCells J D (batch j b)))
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
include e in
theorem count473EnumeratedReady (x : WidthKey I D) (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))

    (A : List (MvPolynomial (baseIndex x ⊕ pointIndex J x) (F n)))
    (g : MvPolynomial (baseIndex x ⊕ pointIndex J x) (F n))
    (ea : A = L.map (decodeEquation (coeff n))) (eg : g = (G.map (decodeEquation (coeff n))).prod)
    [dom : IsDomain (MvPolynomial (Option (baseIndex x ⊕ pointIndex J x)) (F n) ⧸
      Strat22.chartIdeal A g)]
    (root : List (EquationCode (baseIndex x ⊕ pointIndex J x))) (initial : Payload.GeometricFamily.FibreAt (Strat23Support.tableFamily J F cs f N (⟨x,n,root,G⟩ : wideNode J D)) ℂ) (path : CutChain (Legal F J D cs f batch x n G) root L)
    (dim : letI := supportDomain (chartBaseMap A g).toRingHom
           genericZero (RingHom.kerLift (chartBaseMap A g).toRingHom)) :
    readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,L,G⟩) := by
  haveI : Finite (baseIndex x) := Finite.of_injective _ (eB x).injective
  haveI : Finite (pointIndex J x) := Finite.of_injective _ (eX x).injective
  have surj : Function.Surjective (coeff n) := layerSurj F cs f N (Count473.scalars_surjective F) n
  have fibre := (Strat26Reachable.propagate F J D cs f batch e x n G root initial
    (fun _ => True) trivial (fun _ _ _ _ _ _ _ => trivial) path).1
  subst A
  subst g
  exact supportedZeroReady F J E D cs f N eB eX z P rep cross x n L G surj _ _ rfl rfl
    (Strat23Support.chartGood _ _ fibre) dim

#print axioms count473EnumeratedReady
end Q473Plus.Effect.FiniteProof




