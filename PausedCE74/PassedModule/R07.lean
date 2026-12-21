import Q07
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem r07_symplectic_marking (N : ℕ) {H D G : Type}
    [AddCommGroup H] [Finite H] [AddCommGroup D] [CommGroup G]
    (α : H ≃+ ↥(division X.Points N))
    (a b : ↥(division X.Points N) →+ ↥(division X.Points N))
    (ha : Function.LeftInverse b a)
    (A : GroundMap X X) (p : ℕ) (hp : Nat.Coprime p N)
    (clearA : ∀ z, p • (a z).val = A.pts z.val)
    (dual : D →+ D) (μ ν : ↥(division X.Points N) →+ D)
    (eval : D →+ ↥(division X.Points N) →+ Additive G)
    (integral : dual.comp (μ.comp (p • a)) = (p ^ 2 : ℕ) • ν)
    (restricted : ∀ x y, eval (μ (p • a x)) (p • a y) =
      eval (dual (μ (p • a x))) y)
    (standard : H → H → Additive G)
    (marked : ∀ x y, eval (μ (α x)) (α y) = standard x y) :
    ∃ β : H ≃+ ↥(division X.Points N), (∀ x, β x = b (α x)) ∧
      ∀ x y, eval (ν (β x)) (β y) = standard x y := by
  letI : Finite ↥(division X.Points N) := Finite.of_surjective α α.surjective
  have hab : Function.RightInverse b a := by
    intro z
    obtain ⟨w, rfl⟩ := Finite.surjective_of_injective ha.injective z
    rw [ha w]
  let B : ↥(division X.Points N) ≃+ ↥(division X.Points N) :=
    { toFun := b
      invFun := a
      left_inv := hab
      right_inv := ha
      map_add' := b.map_add }
  have hpull : (q07_dual (p • a)).comp ((eval.comp μ).comp (p • a)) =
      (p ^ 2 : ℕ) • (eval.comp ν) := by
    ext x y
    have hi := DFunLike.congr_fun integral x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply] at hi
    change eval (μ (p • a x)) (p • a y) = (p ^ 2 : ℕ) • eval (ν x) y
    rw [restricted, hi, map_nsmul, AddMonoidHom.smul_apply]
  refine ⟨α.trans B, fun _ => rfl, ?_⟩
  intro x y
  exact (q07_marking N α a b (p • a) ha A p hp clearA
    (fun z => by rw [AddMonoidHom.smul_apply]; exact clearA z)
    (eval.comp μ) (eval.comp ν) hpull x y).trans (marked x y)

end Q473Plus.Effect.RankTables
