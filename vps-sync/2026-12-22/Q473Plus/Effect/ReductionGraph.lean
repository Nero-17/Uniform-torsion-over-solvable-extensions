import Q473Plus.Effect.ProductBetti
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.Main Q473.DepthBridge Q473.ModelBridge Q473.PrimeBridge
variable {V G : Type} [AddCommGroup V] [AddCommGroup G] (L : AddSubgroup V)
    {N : ℕ} (t : ↥(division (V ⧸ L) N) ≃+ G)
noncomputable def reductionGraph : AddSubgroup (V × G) where
  carrier := {p | QuotientAddGroup.mk' L p.1 = (t.symm p.2).val}
  zero_mem' := by change QuotientAddGroup.mk' L 0 = (t.symm 0).val;rw [map_zero,map_zero];rfl
  add_mem' := by
    intro x y hx hy
    change QuotientAddGroup.mk' L (x.1 + y.1) = (t.symm (x.2 + y.2)).val
    rw [map_add,map_add]
    exact congrArg₂ (· + ·) hx hy
  neg_mem' := by
    intro x hx
    change QuotientAddGroup.mk' L (-x.1) = (t.symm (-x.2)).val
    rw [map_neg,map_neg]
    exact congrArg Neg.neg hx

theorem reductionGraph_onto (x : G) : ∃ v, (v,x) ∈ reductionGraph L t :=
  QuotientAddGroup.mk'_surjective L (t.symm x).val

theorem reductionGraph_single (v : V) (x y : G)
    (hx : (v,x) ∈ reductionGraph L t) (hy : (v,y) ∈ reductionGraph L t) : x = y := by
  apply t.symm.injective
  apply Subtype.ext
  exact Eq.trans (Eq.symm (show QuotientAddGroup.mk' L v = (t.symm x).val from hx)) hy

theorem reductionGraph_action (f : V →+ V) (preserve : ∀ v ∈ L, f v ∈ L)
    (g : G →+ G)
    (natural : ∀ x, (t.symm (g x)).val =
      QuotientAddGroup.map L L f preserve (t.symm x).val)
    (v : V) (x : G) (h : (v,x) ∈ reductionGraph L t) :
    (f v,g x) ∈ reductionGraph L t := by
  change QuotientAddGroup.mk' L (f v) = (t.symm (g x)).val
  rw [natural,← (show QuotientAddGroup.mk' L v = (t.symm x).val from h)]
  rfl
end Q473Plus.Effect.RankTables
