import TowerOrbitApply

namespace Q473Plus.Cad

theorem tower_compare_quotients {P Q R Y : Type}
    (q : P → Q) (r : P → R)
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (same : ∀ x y, q x = q y ↔ r x = r y)
    (chartQ : Q → Y) (chartR : R → Y)
    (compat : ∀ x, chartQ (q x) = chartR (r x)) :
    ∃ e : Q ≃ R, (∀ x, e (q x) = r x) ∧
      (∀ x, e.symm (r x) = q x) ∧
      (∀ z, chartR (e z) = chartQ z) ∧
      (∀ w, chartQ (e.symm w) = chartR w) := by
  classical
  choose a ha using hq
  choose b hb using hr
  have left (z : Q) : q (b (r (a z))) = z :=
    ((same _ _).mpr (hb (r (a z)))).trans (ha z)
  have right (w : R) : r (a (q (b w))) = w :=
    ((same _ _).mp (ha (q (b w)))).trans (hb w)
  let e : Q ≃ R :=
    { toFun := fun z => r (a z)
      invFun := fun w => q (b w)
      left_inv := left
      right_inv := right }
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (same _ _).mp (ha (q x))
  · intro x
    exact (same _ _).mpr (hb (r x))
  · intro z
    exact (compat (a z)).symm.trans (congrArg chartQ (ha z))
  · intro w
    exact (compat (b w)).trans (congrArg chartR (hb w))

end Q473Plus.Cad
