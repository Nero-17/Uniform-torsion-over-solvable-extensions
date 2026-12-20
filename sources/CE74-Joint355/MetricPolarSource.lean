import MetricAdj

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem polar_source {K E D : Type} [Field K] [Ring E] [StarRing E] [AddCommGroup D]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points →+ D) (ker : ∀ x, p x = 0 → x = 0) (onto : Function.Surjective p)
    (action : Field.absoluteGaloisGroup K → D → D) (dual : E → D → D)
    (definedOver : ∀ a x, p (a • x) = action a (p x))
    (rosati : ∀ f x y, p y = dual f (p x) → (identify (star f)).val x = y) :
    ∃ polar : X.Points ≃ D, (∀ x, polar x = p x) ∧
      (∀ a x, polar (a • x) = action a (polar x)) ∧
      (∀ f x, polar ((identify (star f)).val x) = dual f (polar x)) := by
  have inj : Function.Injective p := by
    intro x y h
    apply sub_eq_zero.mp
    apply ker
    rw [map_sub, h, sub_self]
  refine ⟨Equiv.ofBijective p ⟨inj, onto⟩, fun _ => rfl, definedOver, ?_⟩
  intro f x
  change p ((identify (star f)).val x) = dual f (p x)
  obtain ⟨y, hy⟩ := onto (dual f (p x))
  exact (congrArg p (rosati f x y hy)).trans hy

end Q473Plus.Effect.RankTables
