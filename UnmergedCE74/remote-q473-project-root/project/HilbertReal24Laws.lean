import HilbertGroupLaws

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {G X S T : Scheme.{0}} {h : X ⟶ S} {b : T ⟶ S}
    (p : G ⟶ pullback h h) (third : G ⟶ X)

def graphTriple24 (x y z : Point h b) : Prop :=
  ∃ u : T ⟶ G, u ≫ p = pullback.lift x.val y.val (x.property.trans y.property.symm) ∧
    u ≫ third = z.val

variable [IsIso p] (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)
    (eq : p ≫ a = third)

include eq in
theorem graphTriple24_iff (x y z : Point h b) :
    graphTriple24 p third x y z ↔ sum a ha x y = z := by
  constructor
  · rintro ⟨u, hp, hz⟩
    apply Subtype.ext
    change pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ a = z.val
    rw [← hp, Category.assoc, eq, hz]
  · intro hz
    let t := pullback.lift x.val y.val (x.property.trans y.property.symm)
    refine ⟨t ≫ inv p, by simp [t], ?_⟩
    rw [← eq, ← Category.assoc, Category.assoc t (inv p) p, IsIso.inv_hom_id, Category.comp_id]
    exact congrArg Subtype.val hz

include eq in
theorem graphTriple24_laws (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    (left : ∀ x : Point h b, graphTriple24 p third (unitPoint e he b) x x)
    (comm : ∀ x y z : Point h b, graphTriple24 p third x y z → graphTriple24 p third y x z)
    (assoc : ∀ x y z u v w : Point h b, graphTriple24 p third x y u →
      graphTriple24 p third y z v → graphTriple24 p third u z w → graphTriple24 p third x v w)
    (neg : ∀ x : Point h b, ∃ y : Point h b, graphTriple24 p third x y (unitPoint e he b)) :
    Laws a ha e he b ∧
      ∀ x : Point h b, ∃ y : Point h b, sum a ha x y = unitPoint e he b := by
  simp only [graphTriple24_iff p third a ha eq] at left comm assoc neg
  exact ⟨⟨left, fun x => comm _ _ _ (left x), fun x y => comm y x _ rfl,
    fun x y z => (assoc x y z _ _ _ rfl rfl rfl).symm⟩, neg⟩

end
end Q473Plus.Effect.Payload.HilbertGroup
