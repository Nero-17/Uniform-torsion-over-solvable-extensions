import Q473Plus.Effect.RootMarking
namespace Q473Plus.Effect.RankTables
theorem align_roots {L W : Type*} [Field L] [AddCommGroup W] {N : ℕ} [NeZero N]
    {ζ : L} (hζ : IsPrimitiveRoot ζ N) (e : W ≃+ Additive (rootsOfUnity N L)) :
    ∃ (l : W ≃+ ZMod N) (χ : ZMod N ≃+ Additive (rootsOfUnity N L)),
      (∀ w, χ (l w) = e w) ∧ ∀ x, (e (l.symm x)).toMul.val.val = ζ ^ x.val := by
  obtain ⟨χ,hχ⟩ := root_marking_of_primitive hζ
  let l := e.trans χ.symm
  have eq : ∀ w, χ (l w) = e w := fun w => χ.apply_symm_apply _
  refine ⟨l, χ, eq, ?_⟩
  intro x
  rw [← eq, l.apply_symm_apply]
  have hx : x.val • (1 : ZMod N) = x := by simp
  have h : χ x = x.val • χ 1 := by rw [← map_nsmul, hx]
  rw [h, ← hχ]
  change (((χ 1).toMul.val ^ x.val : Lˣ) : L) = _
  simp
end Q473Plus.Effect.RankTables
