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
local notation "tabOK" => (fun w : wideNode J D => Good (tableFamily J F cs f N w))
local notation "tabRank" => (fun w : wideNode J D => size (tableFamily J F cs f N w))
local notation "dispatchT" => (inputDispatch J E D (wideStart J))
local notation "readyT" => Preparation (rootCheck dispatchT (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) cross))
    (entryGood dispatchT tabOK) (entryRank dispatchT tabRank)

theorem tableOneCutReady (a : wideTables J x)
    (q : EquationCode (baseIndex x ⊕ pointIndex J x)) (d t : ℕ)
    (hit : wideInsideCheck J D eB eX F cs f N z P rep x
      (a.1,a.2.1,q :: a.2.2) (.leaf d) t = true)
    (ok : tabOK ⟨x,a.1,q :: a.2.1,a.2.2⟩)
    (drop : Prod.Lex (· < ·) (· < ·)
      (tabRank ⟨x,a.1,q :: a.2.1,a.2.2⟩) (tabRank ⟨x,a⟩)) :
    readyT (tabRank ⟨x,a⟩) (.inr ⟨x,a⟩) := by
  refine wideOneCutReady F J D cs f N eB eX z P rep cross (x := x)
    (entry := dispatchT) (good := entryGood dispatchT tabOK)
    (rank := entryRank dispatchT tabRank) (limit := tabRank ⟨x,a⟩)
    a q d t hit ok drop ?_
  intro b hb lt
  exact .lower _ hb lt

theorem tableOneCutHit (a : wideTables J x)
    (cert : ∃ (q : EquationCode (baseIndex x ⊕ pointIndex J x)) (d : ℕ),
      wideInsideCheck J D eB eX F cs f N z P rep x
        (a.1,a.2.1,q :: a.2.2) (.leaf d) 0 = true ∧
      tabOK ⟨x,a.1,q :: a.2.1,a.2.2⟩ ∧
      Prod.Lex (· < ·) (· < ·)
        (tabRank ⟨x,a.1,q :: a.2.1,a.2.2⟩) (tabRank ⟨x,a⟩)) :
    readyT (tabRank ⟨x,a⟩) (.inr ⟨x,a⟩) := by
  obtain ⟨q,d,h,ok,lt⟩ := cert
  exact tableOneCutReady F J E D cs f N eB eX z P rep cross (x := x) a q d 0 h ok lt
#print axioms tableOneCutReady
#print axioms tableOneCutHit
end Q473Plus.Effect.FiniteProof
