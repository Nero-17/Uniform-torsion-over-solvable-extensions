import CommonNodeStage
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
set_option maxHeartbeats 1600000
theorem Stage.separateDrops (s : Stage a n) (h : s.Valid) :
    (s.realizedBranch h none).val.r = a.r ∧
    (s.realizedBranch h none).val.d < a.d ∧
    ∀ j : Fin n, (s.realizedBranch h (some j)).val.r < a.r := by
  refine ⟨rfl,?_,?_⟩
  · change a.d.pred < a.d
    have hd := h.hd
    omega
  · intro j
    change a.r.pred < a.r
    have hr := h.hr
    omega
#print axioms Stage.separateDrops
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
