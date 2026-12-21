import InnerPathProjection52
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

theorem innerPathProjectRead52 (a b : wideNode J D) (fs : List (wideNode J D)) (t : ℕ)
    (read : proj a t = some (b,fs)) :
    cross50 a (.project (.inr b) (fs.map Sum.inr)) t = true := by
  apply Bool.or_eq_true_iff.mpr
  exact Or.inl (by simp [project19Check,read])

variable
    (projectOK : ∀ a t b fs, proj a t = some (b,fs) →
      ∃ n : ℕ, ∃ H : GeometricFamily (F n), ∃ V : ∀ i, Set ↥(H.powers.W i),
        (∀ m, 0 < m → (wideOccurs J F (PathScalars40.scalars F) f N) a m → H.occurs m) ∧
        (∀ m, 0 < m → (H.powers.basePart V).occurs m → (wideOccurs J F (PathScalars40.scalars F) f N) b m) ∧
        (∀ i, i < fs.length → ∀ m, 0 < m →
          (H.powers.fibrePart V i).occurs m → (wideOccurs J F (PathScalars40.scalars F) f N) (fs[i]?.getD b) m) ∧
        (∀ z : Spec (CommRingCat.of (F n)) ⟶ H.powers.W fs.length,
          z ≫ H.powers.q fs.length ≫ H.t = 𝟙 _ →
          z (IsLocalRing.closedPoint (F n)) ∉ V fs.length))
    (liftOK : ∀ a t d b, lift a t = some (d,b) → Branches19Tables (wideOccurs J F (PathScalars40.scalars F) f N) a d b)

include projectOK liftOK in
theorem innerPathGeometrySafe52 (a : wideNode J D) (u : Instruction (ℕ ⊕ wideNode J D))
    (t : ℕ) (h : cross50 a u t = true) (m : ℕ) (hm : (wideOccurs J F (PathScalars40.scalars F) f N) a m) :
    sampleCheck root46 m u := by
  rcases Bool.or_eq_true_iff.mp h with hp | hb
  · cases hr : proj a t with
    | none => simp [project19Check,hr] at hp
    | some out =>
      obtain ⟨b,fs⟩ := out
      cases u <;> simp only [project19Check,hr,Bool.false_eq_true,decide_eq_true_eq] at hp
      obtain ⟨rfl,rfl⟩ := hp
      obtain ⟨n,H,V,src,base,child,avoid⟩ := projectOK a t b fs hr
      exact innerPathProjection52 (F := F) (J := J) (E := E) (D := D) (f := f)
        (N := N) b fs H V base child avoid m (fun pos => src m pos hm)
  · exact branches19WideSafe (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i)) D (wideOccurs J F (PathScalars40.scalars F) f N) lift liftOK a u t hb m hm

include projectOK liftOK in
theorem innerPathGeometryBound52
    (w : wideNode J D) (can : CanPost (parseCode verify42) (.inr w))
    (k : ℕ) (hk : (wideOccurs J F (PathScalars40.scalars F) f N) w k) :
    k ≤ postBound (parseCode verify42) (.inr w) can := by
  exact innerPathActualBound46 (F := F) (J := J) (E := E) (D := D)
    (f := f) (N := N) (eB := eB) (eX := eX) (z := z) (P := P) (rep := rep)
    (cross := cross50)
    (innerPathGeometrySafe52 (F := F) (J := J) (E := E) (D := D) (f := f) (N := N)
      (proj := proj) (lift := lift) projectOK liftOK) w can k hk

#print axioms innerPathGeometrySafe52
#print axioms innerPathGeometryBound52
end Q473Plus.Effect.FiniteProof
