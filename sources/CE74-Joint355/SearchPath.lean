import SearchPostStage

namespace Q473Plus.Effect.FiniteProof
open Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags

abbrev BranchPath := List (Σ n : ℕ, ℕ × Option (Fin n))

def descendPath (x : BranchPath) (n i : ℕ) (b : Option (Fin n)) : BranchPath :=
  ⟨n,i,b⟩ :: x

variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))

noncomputable def pathFamily : BranchPath → Ranked K
  | [] => root
  | ⟨n,i,b⟩ :: x => rebuilt A (pathFamily x) n i b

theorem path_labels (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true) (b : Option (Fin n)) :
    pathFamily root A (descendPath x n i b) =
      ((atlasStage A (pathFamily root A x) n i).realizedBranch
        (atlasStage_sound A _ _ _ ok) b).val := by
  simp only [descendPath,pathFamily,rebuilt,ok,↓reduceDIte]

theorem path_good (good : root.family.FibreAt ℂ) (x : BranchPath) :
    (pathFamily root A x).family.FibreAt ℂ := by
  induction x with
  | nil => exact good
  | cons entry x ih =>
    obtain ⟨n,i,b⟩ := entry
    rw [pathFamily,rebuilt]
    split
    · rename_i ok
      exact Stage.branchComplex _ (atlasStage_sound A _ _ _ ok) ih b
    · exact ih

variable (leaf : BranchPath → ℕ → Bool) (gate : BranchPath → ℕ → ℕ → ℕ → Bool)

def pathVerify (x : BranchPath) (u : Instruction BranchPath) (t : ℕ) : Bool :=
  match Encodable.decode (α := ℕ ⊕ ℕ × ℕ × ℕ) t with
  | none => false
  | some (.inl d) => leaf x d &&
      decide (Encodable.encode u = Encodable.encode (Instruction.leaf (α := BranchPath) d))
  | some (.inr (n,i,v)) => gate x n i v &&
      decide (Encodable.encode u = Encodable.encode (projectLabels (descendPath x n i)))

theorem path_progress (x : BranchPath) (good : (pathFamily root A x).family.FibreAt ℂ)
    (hit : (∃ d, leaf x d = true) ∨ ∃ n i v, gate x n i v = true ∧
      atlasTest A (pathFamily root A x) n i = true) :
    Progress (pathVerify leaf gate) (pathFamily root A) x := by
  rcases hit with ⟨d,hd⟩ | ⟨n,i,v,hg,ok⟩
  · refine ⟨.leaf d,Encodable.encode (Sum.inl d : ℕ ⊕ ℕ × ℕ × ℕ),?_,?_⟩
    · unfold pathVerify
      rw [Encodable.encodek]
      simp [hd]
    · simp [plans,Machine.support]
  · refine project_progress (pathFamily root A) x _ (atlasStage_sound A _ _ _ ok)
      (descendPath x n i) (path_labels root A x n i ok) _ good
      (Encodable.encode (Sum.inr (n,i,v) : ℕ ⊕ ℕ × ℕ × ℕ)) ?_
    unfold pathVerify
    rw [Encodable.encodek]
    simp [hg]

#print axioms path_progress
end Q473Plus.Effect.FiniteProof
