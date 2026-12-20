import MetricGeometricCollision
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K E Z H D : Type} [Field K] [Ring E] [StarRing E] [AddCommGroup D]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (b : Z → E) (m : Z → H → X.Points)

def metricMarkedIso (x y : Z) : Prop :=
  ∃ g : Eˣ, (∀ v, dual (g:E) (p ((identify (b y)).val ((identify (g:E)).val v))) =
    p ((identify (b x)).val v)) ∧ ∀ w, (identify (g:E)).val (m x w) = m y w

include ros in
theorem metric_pullback_eq (g : Eˣ) (x y : Z) :
    (∀ v, dual (g:E) (p ((identify (b y)).val ((identify (g:E)).val v))) =
      p ((identify (b x)).val v)) ↔ star (g:E) * b y * (g:E) = b x := by
  constructor
  · intro h
    apply identify.injective
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro v
    rw [map_mul, map_mul]
    apply p.injective
    change p ((identify (star (g:E))).val ((identify (b y)).val ((identify (g:E)).val v))) =
      p ((identify (b x)).val v)
    rw [ros]
    exact h v
  · intro h v
    rw [← ros, ← h, map_mul, map_mul]
    rfl

def metricMarkedSetoid (b : Z → E) (m : Z → H → X.Points) (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x)) :
    Setoid Z where
  r := metricMarkedIso X identify p dual b m
  iseqv := by
    have h := metric_pullback_eq X identify p dual ros b
    refine ⟨?_,?_,?_⟩
    · intro x
      refine ⟨1,(h 1 x x).mpr (by simp),?_⟩
      intro w
      rw [Units.val_one, map_one]
      rfl
    · intro x y e
      obtain ⟨g,hg,hm⟩ := e
      refine ⟨g⁻¹,(h _ _ _).mpr ?_,?_⟩
      · rw [← (h g x y).mp hg]
        have hs : star (↑(g⁻¹) : E) * star (g : E) = 1 := by
          rw [← star_mul, Units.mul_inv, star_one]
        rw [← mul_assoc, ← mul_assoc, hs, one_mul, mul_assoc, Units.mul_inv, mul_one]
      · intro w
        rw [← hm w]
        change (identify (↑(g⁻¹) : E) * identify (g:E)).val (m x w) = m x w
        rw [← map_mul, Units.inv_mul, map_one]
        rfl
    · intro x y z e e'
      obtain ⟨g,hg,hm⟩ := e
      obtain ⟨f,hf,hn⟩ := e'
      refine ⟨f*g,(h _ _ _).mpr ?_,?_⟩
      · rw [Units.val_mul,star_mul,← (h g x y).mp hg,← (h f y z).mp hf]
        simp only [mul_assoc]
      · intro w
        rw [Units.val_mul,map_mul]
        change (identify (f:E)).val ((identify (g:E)).val (m x w)) = m z w
        rw [hm,hn]

end Q473Plus.Effect.RankTables
