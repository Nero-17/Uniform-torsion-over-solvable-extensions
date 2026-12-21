import InnerPathRegistry68
import InnerPathProjection52

namespace Q473Plus.Effect.FiniteProof
open Machine Extend19 Degree SearchProgramRoot Payload Leaf19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem parseAppend75 {α : Type} [Encodable α]
    {v v' : α → Instruction α → ℕ → Bool}
    (step : ∀ x u t, v x u t = true → v' x u t = true)
    (i : ℕ) (out : α × List (Strata α)) (h : parseCode v i = some out) :
    parseCode v' i = some out := by
  unfold parseCode at h ⊢
  obtain ⟨⟨x,u,t⟩,dec,ok⟩ := Option.bind_eq_some_iff.mp h
  change (if v x u t then some (x,plans u) else none) = some out at ok
  refine Option.bind_eq_some_iff.mpr ⟨(x,u,t),dec,?_⟩
  change (if v' x u t then some (x,plans u) else none) = some out
  split at ok
  · rename_i hv
    rw [if_pos (step x u t hv)]
    exact ok
  · contradiction

theorem projectionAppend75 {α : Type} [DecidableEq α]
    (rows extra : List (α × α × List α)) (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (h : project19Check (projectionLookup68 rows) a u t = true) :
    project19Check (projectionLookup68 (rows ++ extra)) a u t = true := by
  by_cases lt : t < rows.length
  · unfold project19Check at h ⊢
    rw [projectionLookup68_append rows extra a t lt]
    exact h
  · have miss : projectionLookup68 rows a t = none := by
      unfold projectionLookup68
      rw [List.getElem?_eq_none (Nat.le_of_not_gt lt)]
      rfl
    simp [project19Check,miss] at h

variable {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ)
    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    (entry : ℕ → Option (wideNode J D))
    (check : ∀ x : WidthKey I D, wideTables J x → Instruction (wideTables J x) → ℕ → Bool)
    (lift : wideNode J D → ℕ → Option (ℕ × wideNode J D))
    (rows extra : List (wideNode J D × wideNode J D × List (wideNode J D)))

def registryVerify75 :=
  rootCheck entry (wideRules J D check
    (fun a u t => project19Check (projectionLookup68 rows) a u t || branches19Check lift a u t))

theorem registryVerifyAppend75 (x : ℕ ⊕ wideNode J D)
    (u : Instruction (ℕ ⊕ wideNode J D)) (t : ℕ)
    (h : registryVerify75 J D entry check lift rows x u t = true) :
    registryVerify75 J D entry check lift (rows ++ extra) x u t = true := by
  unfold registryVerify75 at h ⊢
  cases x with
  | inl i =>
    cases u with
    | extend y => cases y <;> simpa only [rootCheck] using h
    | _ => simpa only [rootCheck] using h
  | inr a =>
    simp only [rootCheck,wideRules,Bool.or_eq_true_iff] at h ⊢
    rcases h with old | hit | branch
    · exact Or.inl old
    · exact Or.inr (Or.inl (projectionAppend75 rows extra a u t hit))
    · exact Or.inr (Or.inr branch)

theorem registryParseAppend75 (i : ℕ) (out : (ℕ ⊕ wideNode J D) × List (Strata (ℕ ⊕ wideNode J D)))
    (h : parseCode (registryVerify75 J D entry check lift rows) i = some out) :
    parseCode (registryVerify75 J D entry check lift (rows ++ extra)) i = some out :=
  parseAppend75 (registryVerifyAppend75 J D entry check lift rows extra) i out h

#print axioms registryParseAppend75
end Q473Plus.Effect.FiniteProof
