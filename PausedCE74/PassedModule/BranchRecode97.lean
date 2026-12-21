import BranchIndex97
import InnerPathParseAppend75
namespace Q473Plus.Effect.FiniteProof
open Machine Extend19 Degree SearchProgramRoot Payload Leaf19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def branchReticket97 {α : Type} [DecidableEq α] (targets : List (α × ℕ × α))
    (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ) : ℕ :=
  match u with
  | .branches d (.inr b) => (branchCommon83 targets).idxOf (a,d,b)
  | _ => t

theorem branchReticketHit97 {α : Type} [DecidableEq α] (old targets : List (α × ℕ × α))
    (sub : old ⊆ targets) (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (hit : branches19Check (branchLookup80 old) a u t = true) :
    branches19Check (branchLookup80 (branchCommon83 targets)) a u
      (branchReticket97 targets a u t) = true := by
  cases h : branchLookup80 old a t with
  | none => simp [branches19Check,h] at hit
  | some pair =>
    obtain ⟨d,b⟩ := pair
    have mem := (branchTicket80_mem old a d b).mpr
      ⟨t,branchLookup80_lt old a t d b h,branches19Check_pass _ a t d b h⟩
    cases u <;> simp only [branches19Check,h,Bool.false_eq_true,decide_eq_true_eq] at hit
    obtain ⟨hd,hb⟩ := hit
    rw [hd,hb]
    exact (branchTicket97_iff targets a _ d b).mpr ⟨sub mem,rfl⟩

variable {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ)
    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    (entry : ℕ → Option (wideNode J D))
    (check : ∀ x : WidthKey I D, wideTables J x → Instruction (wideTables J x) → ℕ → Bool)
    (rows : List (wideNode J D × wideNode J D × List (wideNode J D)))
    (old targets : List (wideNode J D × ℕ × wideNode J D))
local notation "prior97" => registryVerify75 J D entry check (branchLookup80 old) rows
local notation "next97" => registryVerify75 J D entry check (branchLookup80 (branchCommon83 targets)) rows

def branchCode97 (i : ℕ) : ℕ :=
  match Encodable.decode (α := (ℕ ⊕ wideNode J D) × Instruction (ℕ ⊕ wideNode J D) × ℕ) i with
  | some (.inr a,u,t) =>
    if next97 (.inr a) u t then i
    else Encodable.encode ((Sum.inr a : ℕ ⊕ wideNode J D),u,branchReticket97 targets a u t)
  | _ => i

theorem branchRecode97 (sub : old ⊆ targets) (i : ℕ)
    (out : (ℕ ⊕ wideNode J D) × List (Strata (ℕ ⊕ wideNode J D)))
    (hit : parseCode prior97 i = some out) :
    parseCode next97 (branchCode97 J D entry check rows targets i) = some out := by
  unfold parseCode at hit
  obtain ⟨⟨x,u,t⟩,hd,ok⟩ := Option.bind_eq_some_iff.mp hit
  change (if prior97 x u t then some (x,plans u) else none) = some out at ok
  split at ok
  · rename_i yes
    cases Option.some.inj ok
    cases x with
    | inl n =>
      have keep : next97 (.inl n) u t = true := by
        cases u with
        | extend y => cases y <;> simpa only [registryVerify75,rootCheck] using yes
        | _ => simpa only [registryVerify75,rootCheck] using yes
      simp [branchCode97,parseCode,hd,keep]
    | inr a =>
      by_cases keep : next97 (.inr a) u t = true
      · simp [branchCode97,parseCode,hd,keep]
      · have hitBranch : branches19Check (branchLookup80 old) a u t = true := by
          simp only [registryVerify75,rootCheck,wideRules,Bool.or_eq_true_iff] at yes keep
          rcases yes with inside | project | branch
          · exact (keep (Or.inl inside)).elim
          · exact (keep (Or.inr (Or.inl project))).elim
          · exact branch
        have accepted : next97 (.inr a) u (branchReticket97 targets a u t) = true := by
          simp only [registryVerify75,rootCheck,wideRules,Bool.or_eq_true_iff]
          exact Or.inr (Or.inr (branchReticketHit97 old targets sub a u t hitBranch))
        have recode : branchCode97 J D entry check rows targets i =
            Encodable.encode ((Sum.inr a : ℕ ⊕ wideNode J D),u,branchReticket97 targets a u t) := by
          simp only [branchCode97,hd,if_neg keep]
        rw [recode]
        unfold parseCode
        rw [Encodable.encodek]
        simp [accepted]
  · contradiction

#print axioms branchRecode97
end Q473Plus.Effect.FiniteProof
