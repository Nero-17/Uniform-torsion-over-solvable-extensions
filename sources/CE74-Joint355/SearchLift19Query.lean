import SearchLift19Wide
import SearchLeaf19Scoped

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Degree SearchProgramRoot Extend19 Payload.GeometricFamily Payload

variable {K I α : Type} [Field K] [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ) (occ : α → ℕ → Prop)
    {F : Type} [Field F] [NumberField F] [DecidableEq F] [Encodable F]
    (z : F) (P : Coeff) (rep : Payload.Represents P z)
    (decode : α → ℕ → Option (ℕ × α × List (Query F Empty)))

def branches19Read (a : α) (t : ℕ) : Option (ℕ × α) :=
  match decode a t with
  | none => none
  | Option.some (d,b,qs) =>
    if qs.all (fieldDecision decideAtlas z P rep) then some (d,b) else none

theorem branches19Read_iff (a : α) (t d : ℕ) (b : α) :
    branches19Read z P rep decode a t = some (d,b) ↔
    ∃ qs, decode a t = some (d,b,qs) ∧
      ∀ q ∈ qs, Atlas.Query.holds id q (Empty.elim : Empty → AlgebraicClosure F) := by
  have correct : ∀ q, fieldDecision decideAtlas z P rep q = true ↔
      Atlas.Query.holds id q (Empty.elim : Empty → AlgebraicClosure F) :=
    fieldDecision_correct decideAtlas _ _ _ decideAtlas_correct
  constructor
  · intro h
    cases hr : decode a t with
    | none => simp [branches19Read,hr] at h
    | some v =>
      obtain ⟨d',b',qs⟩ := v
      unfold branches19Read at h
      rw [hr] at h
      change (if qs.all (fieldDecision decideAtlas z P rep) then some (d',b') else none) =
        some (d,b) at h
      split at h
      · rename_i ok
        cases Option.some.inj h
        exact ⟨qs,rfl,fun q hq => (correct q).mp (List.all_eq_true.mp ok q hq)⟩
      · contradiction
  · rintro ⟨qs,hr,hq⟩
    have ok : qs.all (fieldDecision decideAtlas z P rep) = true :=
      List.all_eq_true.mpr (fun q h => (correct q).mpr (hq q h))
    simp [branches19Read,hr,ok]

theorem branches19QuerySafe [DecidableEq α]
    (spec : ∀ a t d b qs, decode a t = some (d,b,qs) →
      (∀ q ∈ qs, Atlas.Query.holds id q (Empty.elim : Empty → AlgebraicClosure F)) →
        Branches19Tables occ a d b)
    (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (h : branches19Check (branches19Read z P rep decode) a u t = true)
    (m : ℕ) (hm : occ a m) :
    sampleCheck (nativeRootOccurs E D occ) m u := by
  refine branches19WideSafe E D occ (branches19Read z P rep decode) ?_ a u t h m hm
  intro x k d b hx
  obtain ⟨qs,hr,hq⟩ := (branches19Read_iff z P rep decode x k d b).mp hx
  exact spec x k d b qs hr hq

#print axioms branches19QuerySafe
end Q473Plus.Effect.FiniteProof
