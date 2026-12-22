import Q473Plus.Effect.WeilAdjoint
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
variable {K E : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
    (A : AbelianVariety K) (P : BinaryProduct A A)
    (identify : E ≃+* ↥(geometricEndRing P.variety))

def perfectLevels : Prop :=
  ∀ u : ℕ, 0 < u →
    let G := ↥(division A.Points (3^u))
    let ρ := levelAction P.variety identify (divisionPair P.points (3^u))
    let σ := divisionGalois A (3^u)
    ∃ (W : Type) (pair : G × G → G × G → W),
      (∀ y z, (∀ x, pair x y = pair x z) → y = z) ∧
      (∀ a, ∃ twist : W → W, ∀ x y,
        pair (((σ a).prodCongr (σ a)) x) (((σ a).prodCongr (σ a)) y) = twist (pair x y)) ∧
      ∀ f x y, pair (ρ f x) y = pair x (ρ (star f) y)

theorem rosati_conjugation (analytic : GeometricUniformisation)
    (factor : MilneGeometricFactor P.variety)
    (tr : E →+ ℤ) (pos : ∀ y : E, y ≠ 0 → 0 < tr (star y * y))
    (levels : perfectLevels A P identify)
    (a : Field.absoluteGaloisGroup K) (f : E) :
    realConjugation P.variety identify a (star f) =
      star (realConjugation P.variety identify a f) := by
  apply sub_eq_zero.mp
  apply positive_trace_separates tr pos
  intro u hu
  obtain ⟨W,pair,nd,gal,adj⟩ := levels u hu
  obtain ⟨twist,h⟩ := gal a
  let t := divisionPair P.points (3^u)
  let ρ := levelAction P.variety identify t
  let σ := divisionGalois A (3^u) a
  apply fine_kernel P.variety analytic factor u t identify ρ (levelAction_apply _ _ _)
  exact adjoint_mod_level ρ (σ.prodCongr σ) (realConjugation P.variety identify a)
    (product_level_compat A (3^u) P identify a) pair nd twist h adj f
end Q473Plus.Effect.RankTables
