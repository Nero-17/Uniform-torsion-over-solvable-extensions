import s04_1205_1_pair_a

namespace Q473.CE74.Pair1205A

variable {K A : Type*} [Field K] [AddCommGroup A] (H : Submodule K (A → K))

theorem span_eval [FiniteDimensional K H] :
    Submodule.span K (Set.range (ev H)) = ⊤ := by
  let W : Submodule K (Module.Dual K H) := Submodule.span K (Set.range (ev H))
  have h : W.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro s hs
    rw [Submodule.mem_dualCoannihilator] at hs
    change s = 0
    apply Subtype.ext
    funext x
    have hx : ev H x ∈ W := Submodule.subset_span (Set.mem_range_self x)
    exact hs (ev H x) hx
  change W = ⊤
  exact (Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)).symm.trans
    (by rw [h, Submodule.dualAnnihilator_bot])

theorem eval_ne_zero (free : ∀ x : A, ∃ s : H, s.val x ≠ 0) (x : A) :
    ev H x ≠ 0 := by
  obtain ⟨s, hs⟩ := free x
  intro h
  apply hs
  change ev H x s = 0
  exact congrArg (fun l : H →ₗ[K] K => l s) h

theorem range_eval_ne_zero (free : ∀ x : A, ∃ s : H, s.val x ≠ 0) :
    ∀ l ∈ Set.range (ev H), l ≠ 0 := by
  rintro _ ⟨x, rfl⟩
  exact eval_ne_zero H free x

end Q473.CE74.Pair1205A
