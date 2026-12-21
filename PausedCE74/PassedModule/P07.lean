import N07
import O05

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem p07_integral_marking (u : ℕ) {H D G : Type}
    [AddCommGroup H] [Finite H] [AddCommGroup D] [CommGroup G]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (a b : ↥(division X.Points (3 ^ u)) →+ ↥(division X.Points (3 ^ u)))
    (ha : Function.LeftInverse b a)
    (A : GroundMap X X) (p : ℕ) (hp : p.Prime) (hne : p ≠ 3)
    (clearA : ∀ x, p • (a x).val = A.pts x.val)
    (dual : D →+ D) (μ ν : ↥(division X.Points (3 ^ u)) →+ D)
    (eval : D →+ ↥(division X.Points (3 ^ u)) →+ Additive G)
    (cartier : ∀ χ (y z : ↥(division X.Points (3 ^ u))),
      z.val = A.pts y.val → eval χ z = eval (dual χ) y)
    (integral : dual.comp (μ.comp (p • a)) = (p ^ 2 : ℕ) • ν)
    (x y : H) :
    eval (ν (b (α x))) (b (α y)) = eval (μ (α x)) (α y) := by
  letI : Finite ↥(division X.Points (3 ^ u)) := Finite.of_surjective α α.surjective
  have hab : Function.RightInverse b a := by
    intro z
    obtain ⟨w, rfl⟩ := Finite.surjective_of_injective ha.injective z
    rw [ha w]
  have h := Audit.G82.cartier_integral_pullback hp hne a (p • a)
    (fun z => by rw [AddMonoidHom.smul_apply]) (eval.comp μ) (eval.comp ν)
    (u := u) (by
      intro z
      apply Subtype.ext
      exact z.property) (by
      intro z
      ext w
      have hi := DFunLike.congr_fun integral z
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply] at hi
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply]
      rw [cartier _ w (p • a w) (clearA w), hi, map_nsmul, AddMonoidHom.smul_apply])
    (b (α x)) (b (α y))
  rw [hab (α x), hab (α y)] at h
  exact h.symm

end Q473Plus.Effect.RankTables
