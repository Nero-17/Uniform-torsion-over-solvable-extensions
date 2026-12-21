import ThetaKernelJoin99
namespace Cartier473
theorem thetaFiberChoice99 {S : Type*} {L M : S → Type*}
    [∀ s, AddCommGroup (L s)] [∀ s, AddCommGroup (M s)]
    (P : ∀ s, AddSubgroup (L s)) (φ : ∀ s, L s →+ M s)
    (hker : ∀ s, (φ s).ker ≤ P s)
    (inv : ∀ s, L s →+ L s) (hinv : ∀ s, ∀ t ∈ P s, inv s t = -t)
    (polar : ∀ s, M s)
    (existsRep : ∀ s, ∃ a : L s, inv s a = a ∧ φ s a = polar s)
    (N : ℕ) :
    ∃! c : ∀ s, L s, ∀ s, ∀ b : L s, inv s b = b → φ s b = polar s →
      c s = (2 * N) • b := by
  choose a ha hp using existsRep
  refine ⟨fun s => (2 * N) • a s, ?_, ?_⟩
  · intro s b hb he
    exact (thetaKernelJoin99 (P s) (φ s) (hker s) (inv s) (hinv s)
      (a s) b (ha s) hb ((hp s).trans he.symm)).2.2 N
  · intro c hc
    funext s
    exact hc s (a s) (ha s) (hp s)
end Cartier473
