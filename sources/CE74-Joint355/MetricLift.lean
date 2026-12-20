import MetricAction

namespace Q473Plus.Effect.RankTables

theorem exponential_image_lift {X U D Z : Type} [AddCommGroup X] [AddCommGroup U]
    [AddCommGroup D] (Λ : AddSubgroup U) (exp : U →+ D)
    (onto : Function.Surjective exp) (periods : exp.ker = Λ)
    (j : X →+ D) (inj : Function.Injective j)
    (a : Z → U → U) (f : Z → D → D) (g : Z → X → X)
    (natural : ∀ z v, exp (a z v) = f z (exp v))
    (compatible : ∀ z x, f z (j x) = j (g z x)) :
    ∃ (q : (U ⧸ Λ) ≃+ D) (image : X →+ (U ⧸ Λ)),
      (∀ v, q (QuotientAddGroup.mk' Λ v) = exp v) ∧
      (∀ x, q (image x) = j x) ∧ Function.Injective image ∧
      ∀ z x v, QuotientAddGroup.mk' Λ v = image x →
        QuotientAddGroup.mk' Λ (a z v) = image (g z x) := by
  subst Λ
  let q := QuotientAddGroup.quotientKerEquivOfSurjective exp onto
  let image := q.symm.toAddMonoidHom.comp j
  have coe_exp : ∀ v, q (QuotientAddGroup.mk' exp.ker v) = exp v := fun _ => rfl
  have coe_image : ∀ x, q (image x) = j x := fun x => q.apply_symm_apply (j x)
  refine ⟨q, image, coe_exp, coe_image, q.symm.injective.comp inj, ?_⟩
  intro z x v hv
  apply q.injective
  rw [coe_exp, natural, ← coe_exp v, hv, coe_image, compatible, coe_image]

end Q473Plus.Effect.RankTables
