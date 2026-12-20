import MetricDefinedOver

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem metric_detect_of_transport {K E D : Type} [Field K] [Ring E] [AddCommGroup D]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points →+ D) (ker : ∀ x, p x = 0 → x = 0)
    (action : Field.absoluteGaloisGroup K → D → D)
    (conjugate : ∀ a, ∃ g : E, ∀ x, p ((identify g).val x) = action a (p (a⁻¹ • x)))
    (faith : ∀ f g : E, (∀ (n : ℕ) (y : ↥(division X.Points (3^n))),
      (identify f).val y.val = (identify g).val y.val) → f = g) :
    ∀ a, (∀ n : ℕ, 0 < n → ∀ y : X.Points, n • y = 0 →
      p (a • y) = action a (p y)) → ∀ y, p (a • y) = action a (p y) := by
  intro a onTorsion
  obtain ⟨g,hg⟩ := conjugate a
  have one : ∀ x : X.Points, (identify 1).val x = x := by
    intro x
    rw [map_one]
    rfl
  have eq : g = 1 := by
    apply faith
    intro n y
    have hy : (3:ℕ)^n • y.val = 0 := y.property
    have hi : (3:ℕ)^n • (a⁻¹ • y.val) = 0 := by
      rw [← smul_comm a⁻¹ ((3:ℕ)^n) y.val, hy, smul_zero]
    apply sub_eq_zero.mp
    apply ker
    rw [map_sub, sub_eq_zero, hg, one, ← onTorsion (3^n) (by positivity) _ hi,
      smul_inv_smul]
  intro y
  simpa only [eq, one, inv_smul_smul] using hg (a • y)

end Q473Plus.Effect.RankTables
