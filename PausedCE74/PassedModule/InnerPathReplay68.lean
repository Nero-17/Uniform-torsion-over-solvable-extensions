import InnerPathRegistry68
import InnerPathProjectTables57
import InnerPathProjection52

namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Payload.GeometricFamily Machine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem projectionReplay68 {α : Type} [DecidableEq α]
    (rows : List (α × α × List α)) (a b : α) (fs : List α)
    (member : (a,b,fs) ∈ rows) :
    ∃ t, projectionLookup68 rows a t = some (b,fs) ∧
      project19Check (projectionLookup68 rows) a (.project (.inr b) (fs.map Sum.inr)) t = true := by
  obtain ⟨t,hit⟩ := (projectionLookup68_mem rows a b fs).mpr member
  exact ⟨t,hit,by simp [project19Check,hit]⟩

theorem innerPathReplaySafe68 {I : Type} [DecidableEq I] (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)]
    [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ)
    [∀ i, Encodable (J i)] (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    (rows : List (wideNode J D × wideNode J D × List (wideNode J D)))
    (valid : ∀ a b fs, (a,b,fs) ∈ rows → ProjectionRow68 J F (PathScalars40.scalars F) f N a b fs)
    (a : wideNode J D) (u : Instruction (ℕ ⊕ wideNode J D)) (t : ℕ)
    (hp : project19Check (projectionLookup68 rows) a u t = true)
    (m : ℕ) (hm : wideOccurs J F (PathScalars40.scalars F) f N a m) :
    sampleCheck (nativeRootOccurs
      (fun i => List.map (decodeEquation (PathScalars40.enumerate (F 0))) (E i)) D
      (wideOccurs J F (PathScalars40.scalars F) f N)) m u := by
  cases hr : projectionLookup68 rows a t with
  | none => simp [project19Check,hr] at hp
  | some out =>
    obtain ⟨b,fs⟩ := out
    cases u <;> simp only [project19Check,hr,Bool.false_eq_true,decide_eq_true_eq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    obtain ⟨n,H,V,src,base,child,avoid⟩ := innerPathProjectTables57 J F
      (PathScalars40.scalars F) f N (projectionLookup68 rows)
      (fun c k d gs hit => checkedProjection66
        (projectionTables68 J F (PathScalars40.scalars F) f N rows valid c k d gs hit))
      a t b fs hr
    exact innerPathProjection52 (F := F) (J := J) (E := E) (D := D) (f := f)
      (N := N) b fs H V base child avoid m (fun pos => src m pos hm)

#print axioms projectionReplay68
#print axioms innerPathReplaySafe68
end Q473Plus.Effect.FiniteProof
