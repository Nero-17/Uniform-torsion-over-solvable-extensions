import SearchProjection
import InnerPathActualSafe46
import SearchProject19Wide
import SearchLift19Wide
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
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))
    (lift : wideNode J D → ℕ → Option (ℕ × wideNode J D))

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
local notation "cross50" => (fun a u t => project19Check proj a u t || branches19Check lift a u t)
local notation "verify42" => rootCheck dispatch42 (wideRules J D
  (wideInsideCheck J D eB eX F (PathScalars40.scalars F) f N z P rep) cross50)
local notation "good42" => entryGood dispatch42 (fun w : wideNode J D =>
  Good (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))
local notation "rank42" => entryRank dispatch42 (fun w : wideNode J D =>
  size (Strat23Support.tableFamily J F (PathScalars40.scalars F) f N w))

open Machine
local notation "actual46" => wideOccurs J F (PathScalars40.scalars F) f N
local notation "root46" => nativeRootOccurs
  (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i)) D actual46

open AlgebraicGeometry

theorem innerPathZero52 (a : wideNode J D) : actual46 a 0 := by
  exact ⟨fun _ => 0, ∅, rfl, by simp⟩

theorem innerPathProjection52 (b : wideNode J D) (fs : List (wideNode J D))
    {n : ℕ} (H : GeometricFamily (F n)) (V : ∀ i, Set ↥(H.powers.W i))
    (base : ∀ m, 0 < m → (H.powers.basePart V).occurs m → actual46 b m)
    (child : ∀ i, i < fs.length → ∀ m, 0 < m →
      (H.powers.fibrePart V i).occurs m → actual46 (fs[i]?.getD b) m)
    (avoid : ∀ z : Spec (CommRingCat.of (F n)) ⟶ H.powers.W fs.length,
      z ≫ H.powers.q fs.length ≫ H.t = 𝟙 _ →
      z (IsLocalRing.closedPoint (F n)) ∉ V fs.length)
    (m : ℕ) (hm : 0 < m → H.occurs m) :
    sampleCheck root46 m (.project (.inr b) (fs.map Sum.inr)) := by
  classical
  have zero : ∀ a : wideNode J D, actual46 a 0 :=
    innerPathZero52 (F := F) (J := J) (D := D) (f := f) (N := N)
  by_cases pos : 0 < m
  · obtain ⟨y,hy,⟨s⟩⟩ := hm pos
    let T := H.powers
    refine ⟨Finset.range m,T.good V s,(Finset.card_range _).symm,?_,?_,?_⟩
    · intro h
      rw [Finset.card_range]
      apply base m pos
      refine ⟨y,⟨hy.1,hy.2,?_⟩,⟨s⟩⟩
      intro hit
      exact h ⟨by simp,by rw [Payload.GeometricFamily.Tower.tuple]; exact hit⟩
    · rintro xs hi _ ⟨h,hx⟩
      rw [List.length_map] at hi
      have index : ((fs.map (Sum.inr : wideNode J D → ℕ ⊕ wideNode J D))[xs.length]?).getD
          (.inr b) = Sum.inr (fs[xs.length]?.getD b) := by
        rw [List.getElem?_map]
        cases fs[xs.length]? <;> rfl
      rw [index]
      have send : ∀ k, (T.fibrePart V xs.length).occurs k →
          actual46 (fs[xs.length]?.getD b) k := by
        intro k hk
        cases k with
        | zero => exact zero _
        | succ j => exact child _ hi _ (Nat.succ_pos _) hk
      apply send
      apply T.bad_sample V s hy xs h hx
      · exact fun x ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      · exact fun x ha => (Finset.mem_filter.mp ha).2
    · rintro xs h _ ⟨hh,hit⟩
      rw [List.length_map] at h
      have gen : ∀ j, j = fs.length →
          ∀ z : Spec (CommRingCat.of (F n)) ⟶ T.W j,
          z ≫ T.q j ≫ H.t = 𝟙 _ → z (IsLocalRing.closedPoint (F n)) ∉ V j := by
        rintro _ rfl
        exact avoid
      exact gen _ h _ (by rw [← Category.assoc,(T.tuple s xs hh).property,hy.1]) hit
  · have hzero : m = 0 := Nat.eq_zero_of_not_pos pos
    subst m
    refine ⟨∅,fun _ => False,rfl,fun _ => zero b,?_,?_⟩
    · intro xs hi hs ho
      exact False.elim ho
    · intro xs hi hs ho
      exact ho

#print axioms innerPathZero52
#print axioms innerPathProjection52
end Q473Plus.Effect.FiniteProof
