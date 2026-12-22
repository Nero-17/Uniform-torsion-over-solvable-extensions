import Q473Plus.Effect.AnalyticBetti
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety
variable {K E : Type} [Field K] [Ring E] [StarRing E]
    {A : AbelianVariety K} (P : BinaryProduct A A)
    (identify : E ≃+* ↥(geometricEndRing P.variety))

structure WeilFamily (X : AbelianVariety K) (ident : E ≃+* ↥(geometricEndRing X)) where
  W : ℕ → Type
  [group : ∀ u, AddCommGroup (W u)]
  killed : ∀ u, 0 < u → ∀ x : W u, (3:ℕ)^u • x = 0
  pairing : ∀ u, ↥(division X.Points (3^u)) →+ ↥(division X.Points (3^u)) →+ W u
  perfect : ∀ u, 0 < u → ∀ y z, (∀ x, pairing u x y = pairing u x z) → y = z
  equivariant : ∀ u, 0 < u → ∀ a, ∃ twist : W u → W u, ∀ x y,
    pairing u (divisionGalois X (3^u) a x) (divisionGalois X (3^u) a y) =
      twist (pairing u x y)
  adjoint : ∀ u, 0 < u → ∀ (f : E) (x y x' y' : ↥(division X.Points (3^u))),
    x'.val = (ident f).val x.val → y'.val = (ident (star f)).val y.val →
      pairing u x' y = pairing u x y'

attribute [instance] WeilFamily.group
variable (F : WeilFamily P.variety identify)

theorem family_perfect (D : WeilFamily P.variety identify) : perfectLevels A P identify := by
  apply perfect_from_geometric
  intro u hu
  exact ⟨D.W u,fun x y => D.pairing u x y,D.perfect u hu,D.equivariant u hu,D.adjoint u hu⟩

noncomputable def productWeil (u : ℕ) :
    let G := ↥(division A.Points (3^u))
    G × G →+ G × G →+ F.W u := by
  let t := (divisionPair P.points (3^u)).symm
  exact
    { toFun := fun x => (F.pairing u (t x)).comp t.toAddMonoidHom
      map_zero' := by ext y; simp
      map_add' := by intros; ext y; simp }

theorem productWeil_adj {u : ℕ} (hu : 0 < u) (f : E) (x y) :
    let ρ := levelAction P.variety identify (divisionPair P.points (3^u))
    productWeil P identify F u (ρ f x) y = productWeil P identify F u x (ρ (star f) y) := by
  let t := divisionPair P.points (3^u)
  let ρ := levelAction P.variety identify t
  change F.pairing u (t.symm (ρ f x)) (t.symm y) =
    F.pairing u (t.symm x) (t.symm (ρ (star f) y))
  apply F.adjoint u hu f
  · simpa only [AddEquiv.apply_symm_apply] using levelAction_apply P.variety identify t f (t.symm x)
  · simpa only [AddEquiv.apply_symm_apply] using levelAction_apply P.variety identify t (star f) (t.symm y)
end Q473Plus.Effect.RankTables
