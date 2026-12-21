import Legendre473LocalPairFieldMorphism

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem open_field_lift {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens)
    (hU : (⨆ i, U i) = ⊤) {L : Type} [Field L] (x : Spec (.of L) ⟶ X) :
    ∃ i, ∃ a : Spec (.of L) ⟶ (U i).toScheme, a ≫ (U i).ι = x := by
  let cover := X.openCoverOfIsOpenCover U hU
  obtain ⟨i, y, hy⟩ := cover.exists_eq (x (default : PrimeSpectrum L))
  have hr : Set.range x ⊆ Set.range (U i).ι := by
    rintro _ ⟨p, rfl⟩
    change PrimeSpectrum L at p
    rw [Subsingleton.elim p (default : PrimeSpectrum L)]
    exact ⟨y, by first | exact hy | exact hy.symm⟩
  exact ⟨i, IsOpenImmersion.lift (U i).ι x hr,
    IsOpenImmersion.lift_fac (U i).ι x hr⟩

theorem open_field_lift_over {S : Scheme.{0}} {X : Over S} {ι : Type}
    (U : ι → X.left.Opens) (hU : (⨆ i, U i) = ⊤)
    {L : Type} [Field L] {s : Spec (.of L) ⟶ S} (x : Over.mk s ⟶ X) :
    ∃ i, ∃ a : Over.mk s ⟶ Over.mk ((U i).ι ≫ X.hom), a.left ≫ (U i).ι = x.left := by
  obtain ⟨i, a, ha⟩ := open_field_lift U hU (L := L) x.left
  have hw : a ≫ (U i).ι ≫ X.hom = s := by
    rw [← Category.assoc, ha]
    exact Over.w x
  exact ⟨i, Over.homMk a hw, ha⟩

private abbrev pairDomain473 := fieldTarget ⨯ fieldTarget

theorem local_pair_field_morphism_over {ι : Type} (U : ι → pairDomain473.left.Opens)
    (hU : (⨆ i, U i) = ⊤)
    (f : ∀ i, Over.mk ((U i).ι ≫ pairDomain473.hom) ⟶ fieldTarget)
    (eval : ∀ i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L))
      (a : fieldSource L ⟶ Over.mk ((U i).ι ≫ pairDomain473.hom)),
      a.left ≫ (U i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ f i = fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))) :
    ∃ plus : pairDomain473 ⟶ fieldTarget,
      (∀ i, (U i).ι ≫ plus.left = (f i).left) ∧
      ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L] (p q : Option (FinitePoint L)),
        prod.lift (fieldPoint p) (fieldPoint q) ≫ plus =
          fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q)) := by
  apply local_pair_field_morphism U hU f
  intro i L inst alg char p q a ha
  have hw : a ≫ (U i).ι ≫ pairDomain473.hom = (fieldSource L).hom := by
    rw [← Category.assoc, ha]
    exact Over.w (prod.lift (fieldPoint p) (fieldPoint q))
  let b : fieldSource L ⟶ Over.mk ((U i).ι ≫ pairDomain473.hom) := Over.homMk a hw
  exact congrArg (fun t : fieldSource L ⟶ fieldTarget => t.left) (eval i L p q b ha)

end Q473.Legendre473
