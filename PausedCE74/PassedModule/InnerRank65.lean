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
theorem innerRank65 (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (b q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (inside : tabOK ⟨x,n,b :: L,q :: G⟩)
    (source : Ranked (F n)) (rankS : source.rank = tabRank ⟨x,n,L,G⟩)
    (hr : 0 < source.r)
    (fd : let C := Strat23Support.tableFamily J F cs f N ⟨x,n,b :: L,q :: G⟩
          ∀ u ∈ C.base, topologicalKrullDim
            ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {u})) < source.r.pred) :
    readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,b :: L,q :: G⟩) := by
  have he : source.r = (tabRank ⟨x,n,L,G⟩).1 := congrArg Prod.fst rankS
  rw [he] at hr fd
  exact .lower _ inside (fibreDrop
    (G := Strat23Support.tableFamily J F cs f N ⟨x,n,L,G⟩)
    inside (Nat.pred_lt hr.ne') fd).2

theorem innerRankLeaf65 (a : wideTables J x)
    (cert : (tabRank ⟨x,a⟩).1 = 0 → wideTableZero J D F cs f N x a)
    (one : (tabRank ⟨x,a⟩).1 = 1 → wideTableZero J D F cs f N x a)
    (small : (tabRank ⟨x,a⟩).1 ≤ 1) :
    readyT (tabRank ⟨x,a⟩) (.inr ⟨x,a⟩) := by
  apply wideZeroReady J D eB eX F cs f N z P rep x a
  rcases Nat.eq_zero_or_pos (tabRank ⟨x,a⟩).1 with h | h
  · exact cert h
  · exact one (Nat.le_antisymm small h)

#print axioms innerRank65
#print axioms innerRankLeaf65
end Q473Plus.Effect.FiniteProof
