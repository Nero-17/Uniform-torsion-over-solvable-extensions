import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped ENat

theorem liftChainNative46 {α : Type*} [PartialOrder α] (s : LTSeries α) :
    ∃ t : LTSeries (Set.Ici (s 0)), t.length = s.length := by
  have hs : StrictMono (fun i => s i) := s.strictMono
  let f : Fin (s.length + 1) → Set.Ici (s 0) :=
    fun i => ⟨s i,hs.monotone (Fin.zero_le i)⟩
  have hf : ∀ i : Fin s.length, f i.castSucc < f i.succ := by
    intro i
    change s i.castSucc < s i.succ
    exact hs (Fin.castSucc_lt_succ i)
  exact ⟨⟨s.length,f,hf⟩,rfl⟩

theorem upperChainDimNative46 {α : Type*} [PartialOrder α] (n : WithBot ℕ∞)
    (h : ∀ a : α, Order.krullDim (Set.Ici a) ≤ n) : Order.krullDim α ≤ n := by
  unfold Order.krullDim
  refine iSup_le ?_
  intro s
  obtain ⟨t,ht⟩ := liftChainNative46 s
  have ht' : (t.length : WithBot ℕ∞) ≤ Order.krullDim (Set.Ici (s 0)) := by
    unfold Order.krullDim
    exact le_iSup (fun u : LTSeries (Set.Ici (s 0)) => (u.length : WithBot ℕ∞)) t
  rw [ht] at ht'
  exact ht'.trans (h (s 0))

#print axioms upperChainDimNative46
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
