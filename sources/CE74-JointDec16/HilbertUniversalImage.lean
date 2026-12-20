import HilbertUniversalGraph

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {X S P T : Scheme.{0}} {h : X ⟶ S} {q : P ⟶ S}
    (i : X ⟶ P) (hi : i ≫ q = h)
    (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)

theorem embeddedGraph473_image {b : T ⟶ S} (x y z : Point q b) :
    graphTriple24 (embeddedPair473 i hi) (a ≫ i) x y z ↔
      ∃ u v : Point h b, embeddedPoint473 i hi u = x ∧
        embeddedPoint473 i hi v = y ∧ embeddedPoint473 i hi (sum a ha u v) = z := by
  constructor
  · rintro ⟨t, ht, hz⟩
    have hx : (t ≫ pullback.fst h h) ≫ i = x.val := by
      simpa only [embeddedPair473, Category.assoc, pullback.lift_fst] using
        congrArg (fun m => m ≫ pullback.fst q q) ht
    have hy : (t ≫ pullback.snd h h) ≫ i = y.val := by
      simpa only [embeddedPair473, Category.assoc, pullback.lift_snd] using
        congrArg (fun m => m ≫ pullback.snd q q) ht
    let u : Point h b := ⟨t ≫ pullback.fst h h, by
      have e := congrArg (fun m => m ≫ q) hx
      simpa only [Category.assoc, hi, x.property] using e⟩
    let v : Point h b := ⟨t ≫ pullback.snd h h, by
      have e := congrArg (fun m => m ≫ q) hy
      simpa only [Category.assoc, hi, y.property] using e⟩
    refine ⟨u, v, Subtype.ext hx, Subtype.ext hy, Subtype.ext ?_⟩
    have hp : pullback.lift u.val v.val (u.property.trans v.property.symm) = t := by
      apply pullback.hom_ext
      · exact pullback.lift_fst _ _ _
      · exact pullback.lift_snd _ _ _
    change (pullback.lift u.val v.val (u.property.trans v.property.symm) ≫ a) ≫ i = z.val
    rw [hp, Category.assoc, hz]
  · rintro ⟨u, v, rfl, rfl, rfl⟩
    refine ⟨pullback.lift u.val v.val (u.property.trans v.property.symm), ?_, ?_⟩
    · apply pullback.hom_ext <;>
        simp [embeddedPair473, embeddedPoint473]
    · exact (Category.assoc _ _ _).symm

end
end Q473Plus.Effect.Payload.HilbertGroup
