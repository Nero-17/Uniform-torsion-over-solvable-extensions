import MetricFamilyEmbedding
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K E Z H D : Type} [Field K] [Ring E] [StarRing E] [AddCommGroup D]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (b : Z → E) (m : Z → H → X.Points)

def metricGroundSetoid (Γ : Subgroup (Field.absoluteGaloisGroup K)) (b : Z → E) (m : Z → H → X.Points) (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x)) :
    Setoid Z where
  r := fun x y => ∃ g : Eˣ,
    (∀ a : Γ, ∀ v : X.Points, (identify (g:E)).val (a.val • v) = a.val • (identify (g:E)).val v) ∧
    (∀ v, dual (g:E) (p ((identify (b y)).val ((identify (g:E)).val v))) =
      p ((identify (b x)).val v)) ∧ ∀ w, (identify (g:E)).val (m x w) = m y w
  iseqv := by
    have h := metric_pullback_eq X identify p dual ros b
    refine ⟨?_,?_,?_⟩
    · intro x
      refine ⟨1,by intro a v; rw [Units.val_one,map_one]; rfl,(h 1 x x).mpr (by simp),?_⟩
      intro w
      rw [Units.val_one, map_one]
      rfl
    · intro x y e
      obtain ⟨g,ga,hg,hm⟩ := e
      refine ⟨g⁻¹,?_,(h _ _ _).mpr ?_,?_⟩
      · intro a v
        have inv (w : X.Points) : (identify (↑(g⁻¹):E)).val ((identify (g:E)).val w) = w := by
          change (identify (↑(g⁻¹):E) * identify (g:E)).val w = w
          rw [← map_mul, Units.inv_mul,map_one]
          rfl
        have rev : (identify (g:E)).val ((identify (↑(g⁻¹):E)).val v) = v := by
          change (identify (g:E) * identify (↑(g⁻¹):E)).val v = v
          rw [← map_mul, Units.mul_inv,map_one]
          rfl
        have eq := inv (a.val • (identify (↑(g⁻¹):E)).val v)
        rw [ga,rev] at eq
        exact eq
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
      obtain ⟨g,ga,hg,hm⟩ := e
      obtain ⟨f,fa,hf,hn⟩ := e'
      refine ⟨f*g,?_,(h _ _ _).mpr ?_,?_⟩
      · intro a v
        rw [Units.val_mul,map_mul]
        change (identify (f:E)).val ((identify (g:E)).val (a.val • v)) =
          a.val • (identify (f:E)).val ((identify (g:E)).val v)
        rw [ga,fa]
      · rw [Units.val_mul,star_mul,← (h g x y).mp hg,← (h f y z).mp hf]
        simp only [mul_assoc]
      · intro w
        rw [Units.val_mul,map_mul]
        change (identify (f:E)).val ((identify (g:E)).val (m x w)) = m z w
        rw [hm,hn]

noncomputable def metric_forget_embedding (Γ : Subgroup (Field.absoluteGaloisGroup K))
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x)) :
    Quotient (metricMarkedSetoid X identify p dual b m ros) ↪
      Quotient (metricGroundSetoid X identify p dual Γ b m ros) where
  toFun z := Quotient.mk _ z.out
  inj' := by
    intro x y h
    have e : (metricGroundSetoid X identify p dual Γ b m ros).r x.out y.out := Quotient.exact h
    obtain ⟨g,_,hp,hm⟩ := e
    have r : (metricMarkedSetoid X identify p dual b m ros).r x.out y.out := ⟨g,hp,hm⟩
    exact (Quotient.out_eq x).symm.trans ((Quotient.sound r).trans (Quotient.out_eq y))

#print axioms metric_forget_embedding
end Q473Plus.Effect.RankTables

