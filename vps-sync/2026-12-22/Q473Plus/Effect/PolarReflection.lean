import Q473Plus.Effect.WeilBetti
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473Plus.Effect.Coleman
variable {K E H : Type} [Field K] [Ring E] [StarRing E] [AddCommGroup H]
    {A : AbelianVariety K} (P : BinaryProduct A A)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {D : Type} (μ : P.variety.Points → D) (inj : Function.Injective μ)
    (dual : ↥(geometricEndRing P.variety) → D → D)
    (adj : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (N : ℕ)

include inj adj in
theorem polar_reflection (B C : E)
    (β δ : H ≃+ ↥(division A.Points N) × ↥(division A.Points N))
    (u : (↥(geometricEndRing P.variety))ˣ)
    (polar : ∀ x, μ ((identify B).val x) = dual u.val (μ ((identify C).val (u.val.val x))))
    (level : ∀ w, u.val.val ((divisionPair P.points N).symm (β w)).val =
      ((divisionPair P.points N).symm (δ w)).val) :
    ∃ f : Eˣ, star (f:E) * C * (f:E) = B ∧
      ∀ w, levelAction P.variety identify (divisionPair P.points N) (f:E) (β w) = δ w := by
  let f := Units.map identify.symm.toMonoidHom u
  have hf : identify f.val = u.val := identify.apply_symm_apply u.val
  refine ⟨f,?_,?_⟩
  · apply identify.injective
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    apply inj
    rw [map_mul,map_mul]
    change μ ((identify (star f.val)).val ((identify C).val ((identify f.val).val x))) = _
    rw [← adj,hf]
    exact (polar x).symm
  · intro w
    let t := divisionPair P.points N
    apply t.symm.injective
    apply Subtype.ext
    have h := levelAction_apply P.variety identify t f.val (t.symm (β w))
    rw [t.apply_symm_apply,hf] at h
    exact h.trans (level w)

include inj adj in
theorem polar_fine {Y : Type}
    (Valid : invariantRing (realConjugation P.variety identify) →
      (H ≃+ ↥(division A.Points N) × ↥(division A.Points N)) → Prop)
    (code : ∀ B β, Valid B β → Y)
    (reflect : ∀ B C β δ (h : Valid B β) (h' : Valid C δ), code B β h = code C δ h' →
      ∃ u : (↥(geometricEndRing P.variety))ˣ,
        (∀ x, μ ((identify B.val).val x) = dual u.val (μ ((identify C.val).val (u.val.val x)))) ∧
        ∀ w, u.val.val ((divisionPair P.points N).symm (β w)).val =
          ((divisionPair P.points N).symm (δ w)).val) :
    ∀ B C β δ (h : Valid B β) (h' : Valid C δ), code B β h = code C δ h' →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧
        ∀ w, levelAction P.variety identify (divisionPair P.points N) (f:E) (β w) = δ w := by
  intro B C β δ h h' eq
  obtain ⟨u,hp,hl⟩ := reflect B C β δ h h' eq
  exact polar_reflection P identify μ inj dual adj N B.val C.val β δ u hp hl
end Q473Plus.Effect.RankTables
