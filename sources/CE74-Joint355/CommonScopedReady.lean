import CommonLayerCount
namespace Q473Plus.Effect.FiniteProof
open Extend19
variable {I : Type} [DecidableEq I] {J : I → Type} {D : ℕ}
    [DecidableEq (LayerNode J D)] [Encodable (LayerNode J D)]
    {entry : ℕ → Option (LayerNode J D)}
    {check : ∀ x : I × Fin D, LayerTables J x → Instruction (LayerTables J x) → ℕ → Bool}
    {cross : LayerNode J D → Instruction (ℕ ⊕ LayerNode J D) → ℕ → Bool}
    {good : ℕ ⊕ LayerNode J D → Prop} {rank : ℕ ⊕ LayerNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {x : I × Fin D} {a b d : LayerTables J x} {m t : ℕ}
local notation "Ready" => Preparation (rootCheck entry (joinedRules J D check cross)) good rank limit

theorem scopedLeaf (h : check x a (.leaf m) t = true) :
    Ready (.inr ⟨x,a⟩) := by
  apply Preparation.leaf (t := t) (d := m)
  exact Bool.or_eq_true_iff.mpr (.inl h)

theorem scopedExtend (h : check x a (.extend b) t = true) (hb : Ready (.inr ⟨x,b⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  refine Preparation.extend (t := t) ?_ hb
  apply Bool.or_eq_true_iff.mpr
  left
  simp [checkWithin,projectTag,h]

theorem scopedSplit (h : check x a (.split b d) t = true)
    (hb : Ready (.inr ⟨x,b⟩)) (hd : Ready (.inr ⟨x,d⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  refine Preparation.split (t := t) ?_ hb hd
  apply Bool.or_eq_true_iff.mpr
  left
  simp [checkWithin,projectTag,h]
#print axioms scopedLeaf
#print axioms scopedExtend
#print axioms scopedSplit
end Q473Plus.Effect.FiniteProof