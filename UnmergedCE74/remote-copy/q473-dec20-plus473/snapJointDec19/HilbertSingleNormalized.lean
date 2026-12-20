import HilbertSingleUniversal
namespace Q473Plus.Effect.Payload.HilbertSingle
variable {L G : Type} [Field L] [Fintype G] [DecidableEq G] {n d : ℕ} (p : G ↪ Exp n d)

theorem normalized_chart (a : G → Exp n d → L) (unit : ∀ i j, a i (p j) = if i = j then 1 else 0) :
    ∃! z : Free p → L, chartRow p (pad p z) = a := by
  let z : Free p → L := fun b => a b.1 b.2.val
  refine ⟨z, ?_, ?_⟩
  · funext i b
    by_cases h : ∃ j, p j = b
    · obtain ⟨j,rfl⟩ := h
      rw [chartRow_pivot, unit]
    · have hn : p i ≠ b := fun e => h ⟨i,e⟩
      simp [chartRow, pad, hn, h, z]
  · intro y hy
    funext b
    rw [← free_readback p y b, hy]


#print axioms normalized_chart
end Q473Plus.Effect.Payload.HilbertSingle

