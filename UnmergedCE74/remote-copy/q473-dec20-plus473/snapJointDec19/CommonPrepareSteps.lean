import CommonPrepare
import SearchPostStage
namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α] [Encodable α]
    {verify : α → Instruction α → ℕ → Bool} {good : α → Prop} {rank : α → ℕ × ℕ}
    {bound : ℕ × ℕ} {x y z : α} {t d : ℕ}

theorem Preparation.leaf (yes : verify x (.leaf d) t = true) :
    Preparation verify good rank bound x :=
  .node x _ t yes (by simp [plans,support])

theorem Preparation.split (yes : verify x (.split y z) t = true)
    (l : Preparation verify good rank bound y) (r : Preparation verify good rank bound z) :
    Preparation verify good rank bound x := by
  apply Preparation.node x _ t yes
  intro a ha
  simp [plans,support] at ha
  rcases ha with rfl | rfl
  · exact l
  · exact r

theorem Preparation.restrict {ps : List α} (yes : verify x (.restrict ps) t = true)
    (each : ∀ y ∈ ps, Preparation verify good rank bound y) :
    Preparation verify good rank bound x := by
  apply Preparation.node x _ t yes
  intro a ha
  obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  simp [support] at mem
  exact mem.symm ▸ each y hy

theorem Preparation.branches (yes : verify x (.branches d y) t = true)
    (child : Preparation verify good rank bound y) : Preparation verify good rank bound x := by
  apply Preparation.node x _ t yes
  simpa [plans,support] using child

theorem Preparation.extend (yes : verify x (.extend y) t = true)
    (child : Preparation verify good rank bound y) : Preparation verify good rank bound x := by
  apply Preparation.node x _ t yes
  simpa [plans,support] using child

theorem Preparation.project {n : ℕ} (code : Option (Fin n) → α)
    (yes : verify x (projectLabels code) t = true)
    (child : ∀ i, Preparation verify good rank bound (code i)) :
    Preparation verify good rank bound x := by
  apply Preparation.node x _ t yes
  intro a ha
  obtain ⟨i,rfl⟩ := project_child code a ha
  exact child i
#print axioms Preparation.split
#print axioms Preparation.restrict
#print axioms Preparation.branches
#print axioms Preparation.extend
#print axioms Preparation.project
end Q473Plus.Effect.FiniteProof
