import InnerPathParentNative42
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {x : WidthKey I D}
open Strat22 Strat23Support

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
open Topology TopologicalSpace
open Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 750000
open CategoryTheory
local notation "dispatch42" => inputDispatch J E D (wideStart J)
local notation "verify42" => rootCheck dispatch42 (wideRules J D
  (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) cross)
local notation "good42" => entryGood dispatch42 (fun w : wideNode J D =>
  Good (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))
local notation "rank42" => entryRank dispatch42 (fun w : wideNode J D =>
  size (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))

open Machine
local notation "actual46" => wideOccurs J F (PathScalars40.scalars F) f N
local notation "root46" => nativeRootOccurs
  (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i)) D actual46

theorem innerPathActualSafe46
    (crossSafe : ∀ a u t, cross a u t = true → ∀ k, actual46 a k → sampleCheck root46 k u) :
    ∀ a u t, verify42 a u t = true → ∀ k, root46 a k → sampleCheck root46 k u := by
  apply rootSafe (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i))
    D actual46 dispatch42 (wideRules J D
      (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) cross)
  · exact dispatchEqn J E D (wideStart J) (PathScalars40.enumerate (F 0)) actual46
      (fun w => wideStartSound J F (PathScalars40.scalars F) f N
        (PathScalars40.enumerate (F 0)) rfl (inputChoice J E D w))
  · intro a u t ok k hk
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact checkWithinSound
        (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep)
        (wideLocal J F (PathScalars40.scalars F) f N) root46 (fun _ _ => rfl)
        (wideInsideSafe J D eB eX F (PathScalars40.scalars F) f N z P rep) a u t h k hk
    · exact crossSafe a u t h k hk

theorem innerPathActualBound46
    (crossSafe : ∀ a u t, cross a u t = true → ∀ k, actual46 a k → sampleCheck root46 k u)
    (w : wideNode J D) (can : CanPost (parseCode verify42) (.inr w))
    (k : ℕ) (hk : actual46 w k) :
    k ≤ postBound (parseCode verify42) (.inr w) can := by
  have safe := innerPathActualSafe46 (F := F) (J := J) (E := E) (D := D)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (cross := cross) crossSafe
  let ticket := postTicket (parseCode verify42) (.inr w) can
  exact post_sound (parseCode verify42) root46 (parse_local verify42 _ safe)
    ticket.val [] (by simp)
    ((Sum.inr w : ℕ ⊕ wideNode J D), postBound (parseCode verify42) (.inr w) can)
    (value_mem (Sum.inr w : ℕ ⊕ wideNode J D) (post (parseCode verify42) ticket.val []) ticket.property)
    k hk

#print axioms innerPathActualSafe46
#print axioms innerPathActualBound46
end Q473Plus.Effect.FiniteProof
