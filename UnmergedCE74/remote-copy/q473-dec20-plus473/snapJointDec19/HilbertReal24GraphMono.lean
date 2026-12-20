import HilbertReal24Laws

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graphTriple24_unique_lift {G X S T : Scheme.{0}} {h : X ⟶ S}
    (p : G ⟶ pullback h h) (third : G ⟶ X)
    (base : third ≫ h = p ≫ pullback.fst h h ≫ h)
    [Mono (pullback.lift p third base.symm)]
    (func : ∀ (b : T ⟶ S) (x y : Point h b), ∃! z : Point h b, graphTriple24 p third x y z)
    (t : T ⟶ pullback h h) : ∃! u : T ⟶ G, u ≫ p = t := by
  let b := t ≫ pullback.fst h h ≫ h
  let x : Point h b := ⟨t ≫ pullback.fst h h, Category.assoc _ _ _⟩
  let y : Point h b := ⟨t ≫ pullback.snd h h, by
    unfold b
    rw [Category.assoc, pullback.condition]⟩
  have ht : pullback.lift x.val y.val (x.property.trans y.property.symm) = t := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  obtain ⟨z, ⟨u, hp, hz⟩, uniq⟩ := func b x y
  refine ⟨u, hp.trans ht, ?_⟩
  intro v hv
  let w : Point h b := ⟨v ≫ third, by
    unfold b
    rw [Category.assoc, base, ← Category.assoc v p, hv]⟩
  have hw : w = z := uniq w ⟨v, hv.trans ht.symm, rfl⟩
  apply (cancel_mono (pullback.lift p third base.symm)).mp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst]
    exact hv.trans (hp.trans ht).symm
  · rw [Category.assoc, Category.assoc, pullback.lift_snd]
    exact (congrArg Subtype.val hw).trans hz.symm

#print axioms graphTriple24_unique_lift
end Q473Plus.Effect.Payload.HilbertGroup
