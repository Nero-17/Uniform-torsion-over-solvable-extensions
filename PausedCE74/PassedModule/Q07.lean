import P07

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

def q07_dual {T G : Type*} [AddCommGroup T] [CommGroup G]
    (F : T →+ T) : (T →+ Additive G) →+ (T →+ Additive G) where
  toFun χ := χ.comp F
  map_zero' := by ext x; rfl
  map_add' χ ψ := by ext x; rfl

theorem q07_cancel_level {G : Type*} [CommGroup G] {N p : ℕ}
    (hc : Nat.Coprime p N) (x y : Additive G)
    (hx : N • x = 0) (hy : N • y = 0)
    (he : (p ^ 2 : ℕ) • x = (p ^ 2 : ℕ) • y) : x = y := by
  have h₁ : (x - y).toMul ^ N = 1 := by
    exact congrArg Additive.toMul (show N • (x - y) = 0 by
      rw [smul_sub, hx, hy, sub_zero])
  have h₂ : (x - y).toMul ^ (p ^ 2 : ℕ) = 1 := by
    exact congrArg Additive.toMul (show (p ^ 2 : ℕ) • (x - y) = 0 by
      rw [smul_sub, he, sub_self])
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₂)
    (orderOf_dvd_of_pow_eq_one h₁)
  rw [(hc.pow_left 2).gcd_eq_one] at hd
  have ho := pow_orderOf_eq_one (x - y).toMul
  rw [Nat.eq_one_of_dvd_one hd, pow_one] at ho
  exact sub_eq_zero.mp (congrArg Additive.ofMul ho)

variable {K : Type} [Field K] {X : AbelianVariety K}

theorem q07_marking (N : ℕ) {H G : Type}
    [AddCommGroup H] [Finite H] [CommGroup G]
    (α : H ≃+ ↥(division X.Points N))
    (a b F : ↥(division X.Points N) →+ ↥(division X.Points N))
    (ha : Function.LeftInverse b a)
    (A : GroundMap X X) (p : ℕ) (hp : Nat.Coprime p N)
    (clearA : ∀ z, p • (a z).val = A.pts z.val)
    (hF : ∀ z, (F z).val = A.pts z.val)
    (μ ν : ↥(division X.Points N) →+ ↥(division X.Points N) →+ Additive G)
    (integral : (q07_dual F).comp (μ.comp F) = (p ^ 2 : ℕ) • ν)
    (x y : H) :
    ν (b (α x)) (b (α y)) = μ (α x) (α y) := by
  letI : Finite ↥(division X.Points N) := Finite.of_surjective α α.surjective
  have hab : Function.RightInverse b a := by
    intro z
    obtain ⟨w, rfl⟩ := Finite.surjective_of_injective ha.injective z
    rw [ha w]
  have hf : ∀ z, F z = p • a z := fun z =>
    Subtype.ext ((hF z).trans (clearA z).symm)
  have ht (χ : ↥(division X.Points N) →+ Additive G)
      (z : ↥(division X.Points N)) : N • χ z = 0 := by
    have hz : N • z = 0 := Subtype.ext z.property
    rw [← map_nsmul, hz, map_zero]
  apply q07_cancel_level hp _ _ (ht _ _) (ht _ _)
  have he := DFunLike.congr_fun (DFunLike.congr_fun integral (b (α x))) (b (α y))
  change μ (F (b (α x))) (F (b (α y))) =
    (p ^ 2 : ℕ) • ν (b (α x)) (b (α y)) at he
  rw [hf, hf, hab, hab] at he
  simpa only [map_nsmul, AddMonoidHom.smul_apply, smul_smul, pow_two] using he.symm

end Q473Plus.Effect.RankTables
