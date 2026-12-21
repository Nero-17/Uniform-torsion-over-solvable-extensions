import CMark

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {K : Type} [Field K] {X : AbelianVariety K}
  {A : Type} [AddCommGroup A]

theorem h82_nsmul_equiv (p : ℕ) (cancel : Function.Injective (fun x : A => p • x))
    (act : Field.absoluteGaloisGroup K → A →+ A) (T : A ≃+ A)
    (scaled : ∀ σ x, p • T (act σ x) = act σ (p • T x)) :
    (∀ σ x, T (act σ x) = act σ (T x)) ∧
    (∀ σ x, T.symm (act σ x) = act σ (T.symm x)) := by
  have ht : ∀ σ x, T (act σ x) = act σ (T x) := by
    intro σ x
    apply cancel
    exact (scaled σ x).trans (map_nsmul (act σ) (T x) p)
  refine ⟨ht, ?_⟩
  intro σ x
  apply T.injective
  rw [T.apply_symm_apply, ht, T.apply_symm_apply]

theorem h82_cMark_level (N p : ℕ)
    (cancel : Function.Injective (fun x : A => p • x))
    (act : Field.absoluteGaloisGroup K → A →+ A) (T : A ≃+ A)
    (scaled : ∀ σ x, p • T (act σ x) = act σ (p • T x))
    (π : A →+ ↥(division X.Points N)) (onto : Function.Surjective π)
    (gal : ∀ σ x, σ • (π x).val = (π (act σ x)).val)
    (u : ↥(division X.Points N) ≃+ ↥(division X.Points N))
    (reduce : ∀ x, π (T x) = u (π x))
    {H : Type} [AddCommGroup H] (α : H ≃+ ↥(division X.Points N))
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (u (α w)).val = (u.symm (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points N)),
      f (σ • x.val) = σ • f x.val := by
  have ht := (h82_nsmul_equiv p cancel act T scaled).1
  have hu : ∀ (σ : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points N)),
      σ • x.val = y.val → σ • (u x).val = (u y).val := by
    intro σ x y h
    obtain ⟨z, rfl⟩ := onto x
    have hy : π (act σ z) = y := Subtype.ext ((gal σ z).symm.trans h)
    rw [← reduce, gal, ← ht, reduce, hy]
  refine cMark_level_descent N α u u.symm hu ?_ f marked
  intro σ x y h
  let z : ↥(division X.Points N) := ⟨σ • (u.symm x).val, by
    change N • (σ • (u.symm x).val) = 0
    rw [smul_comm, show N • (u.symm x).val = 0 from (u.symm x).property, smul_zero]⟩
  have hz := hu σ (u.symm x) z rfl
  rw [u.apply_symm_apply, h] at hz
  have he : y = u z := Subtype.ext hz
  exact congrArg (fun w : ↥(division X.Points N) => w.val)
    ((congrArg u.symm he).trans (u.symm_apply_apply z)).symm

end Q473Plus.Effect.RankTables
