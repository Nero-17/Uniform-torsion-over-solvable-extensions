import HilbertReal24GraphBase

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {X S P T : Scheme.{0}} {h : X ⟶ S} {q : P ⟶ S}
    (i : X ⟶ P) (hi : i ≫ q = h)
    (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)

def embeddedPair473 : pullback h h ⟶ pullback q q :=
  pullback.lift (pullback.fst h h ≫ i) (pullback.snd h h ≫ i)
    (by rw [Category.assoc, Category.assoc, hi, pullback.condition])

def embeddedPoint473 {b : T ⟶ S} (x : Point h b) : Point q b :=
  ⟨x.val ≫ i, by rw [Category.assoc, hi, x.property]⟩

include ha in
theorem embeddedGraph473_over :
    (a ≫ i) ≫ q = embeddedPair473 i hi ≫ pullback.fst q q ≫ q := by
  rw [Category.assoc, hi, ha, ← Category.assoc, embeddedPair473,
    pullback.lift_fst, Category.assoc, hi]

variable [Mono i]

theorem embeddedPair473_mono : Mono (embeddedPair473 i hi) := by
  constructor
  intro Z f g e
  apply pullback.hom_ext
  · apply (cancel_mono i).mp
    simpa only [embeddedPair473, Category.assoc, pullback.lift_fst] using
      congrArg (fun m => m ≫ pullback.fst q q) e
  · apply (cancel_mono i).mp
    simpa only [embeddedPair473, Category.assoc, pullback.lift_snd] using
      congrArg (fun m => m ≫ pullback.snd q q) e

include ha in
theorem embeddedGraph473_iff {b : T ⟶ S} (x y z : Point h b) :
    graphTriple24 (embeddedPair473 i hi) (a ≫ i)
      (embeddedPoint473 i hi x) (embeddedPoint473 i hi y) (embeddedPoint473 i hi z) ↔
      sum a ha x y = z := by
  let t := pullback.lift x.val y.val (x.property.trans y.property.symm)
  have ht : t ≫ embeddedPair473 i hi =
      pullback.lift (embeddedPoint473 i hi x).val (embeddedPoint473 i hi y).val
        ((embeddedPoint473 i hi x).property.trans (embeddedPoint473 i hi y).property.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, embeddedPair473, pullback.lift_fst, pullback.lift_fst,
        ← Category.assoc]
      exact congrArg (fun m => m ≫ i) (pullback.lift_fst x.val y.val
        (x.property.trans y.property.symm))
    · rw [Category.assoc, embeddedPair473, pullback.lift_snd, pullback.lift_snd,
        ← Category.assoc]
      exact congrArg (fun m => m ≫ i) (pullback.lift_snd x.val y.val
        (x.property.trans y.property.symm))
  constructor
  · rintro ⟨u, hu, hz⟩
    letI := embeddedPair473_mono i hi
    have eq : u = t := (cancel_mono (embeddedPair473 i hi)).mp (hu.trans ht.symm)
    subst u
    apply Subtype.ext
    change t ≫ a = z.val
    exact (cancel_mono i).mp ((Category.assoc _ _ _).trans hz)
  · intro e
    refine ⟨t, ht, ?_⟩
    rw [← Category.assoc]
    exact congrArg (fun m => m ≫ i) (show t ≫ a = z.val from congrArg Subtype.val e)

end
end Q473Plus.Effect.Payload.HilbertGroup
