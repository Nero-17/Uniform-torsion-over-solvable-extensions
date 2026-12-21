import CMark
import K05

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem l05_marked_level_descent (N : ℕ) {H : Type} [AddCommGroup H] [Finite H]
    (α : H ≃+ ↥(division X.Points N))
    (a b c d : ↥(division X.Points N) →+ ↥(division X.Points N))
    (ha : Function.LeftInverse b a) (hc : Function.LeftInverse d c)
    (ea : ∀ (σ : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points N)),
      σ • x.val = y.val → σ • (a x).val = (a y).val)
    (ec : ∀ (σ : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points N)),
      σ • x.val = y.val → σ • (c x).val = (c y).val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (b (α w)).val = (d (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points N)),
      f (σ • x.val) = σ • f x.val := by
  letI : Finite ↥(division X.Points N) := Finite.of_surjective α α.surjective
  have stable (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points N)) :
      ∃ y : ↥(division X.Points N), σ • x.val = y.val := by
    refine ⟨⟨σ • x.val, ?_⟩, rfl⟩
    change N • (σ • x.val) = 0
    rw [smul_comm, show N • x.val = 0 from x.property, smul_zero]
  exact cMark_level_descent (X := X) N α
    (k05_level_equiv a b ha).symm (k05_level_equiv c d hc).symm
    (k05_inverse_on_points (fun x : ↥(division X.Points N) => x.val)
      stable a b ha ea Subtype.val_injective)
    (k05_inverse_on_points (fun x : ↥(division X.Points N) => x.val)
      stable c d hc ec Subtype.val_injective)
    f marked

end Q473Plus.Effect.RankTables
