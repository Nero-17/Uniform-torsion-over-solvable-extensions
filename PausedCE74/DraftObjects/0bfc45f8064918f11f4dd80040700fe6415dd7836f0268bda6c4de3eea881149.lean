import Legendre473FieldHitsUnique

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem unique_actual_addition_of_point_neighborhoods
    (charts : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (z : (fieldSource L).left),
      ∃ U : pairOpenSource.left.Opens,
        (prod.lift (fieldPoint p) (fieldPoint q)).left z ∈ U ∧
        ∃ f : U.toScheme ⟶ fieldTarget.left,
          f ≫ fieldTarget.hom = U.ι ≫ pairOpenSource.hom ∧
          ∀ (M : Type) [Field M] [Algebra ℚ M] [CharZero M]
            (v w : Option (FinitePoint M)) (a : (fieldSource M).left ⟶ U.toScheme),
            a ≫ U.ι = (prod.lift (fieldPoint v) (fieldPoint w)).left →
            a ≫ f =
              (fieldPoint ((pointEquiv M).symm (pointEquiv M v + pointEquiv M w))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  classical
  have neighborhoods (x : pairOpenSource.left) :
      ∃ U : pairOpenSource.left.Opens, x ∈ U ∧
        ∃ f : U.toScheme ⟶ fieldTarget.left,
          f ≫ fieldTarget.hom = U.ι ≫ pairOpenSource.hom ∧
          ∀ (M : Type) [Field M] [Algebra ℚ M] [CharZero M]
            (v w : Option (FinitePoint M)) (a : (fieldSource M).left ⟶ U.toScheme),
            a ≫ U.ι = (prod.lift (fieldPoint v) (fieldPoint w)).left →
            a ≫ f =
              (fieldPoint ((pointEquiv M).symm (pointEquiv M v + pointEquiv M w))).left := by
    let L : Type := pairOpenSource.left.residueField x
    let u : Spec (.of L) ⟶ pairOpenSource.left := pairOpenSource.left.fromSpecResidueField x
    obtain ⟨r, hr⟩ := Spec.map_surjective (u ≫ pairOpenSource.hom)
    letI : Algebra ℚ L := r.hom.toAlgebra
    letI : CharZero L := ⟨by
      intro m n h
      apply Nat.cast_injective (R := ℚ)
      apply (algebraMap ℚ L).injective
      simpa only [map_natCast] using h⟩
    let t : fieldSource L ⟶ pairOpenSource := Over.homMk u hr.symm
    obtain ⟨p, hp⟩ := (fieldPoint_bijective (K := L)).surjective (t ≫ prod.fst)
    obtain ⟨q, hq⟩ := (fieldPoint_bijective (K := L)).surjective (t ≫ prod.snd)
    have ht : prod.lift (fieldPoint p) (fieldPoint q) = t := by
      apply prod.hom_ext
      · rw [prod.lift_fst, hp]
      · rw [prod.lift_snd, hq]
    obtain ⟨U, hu, hf⟩ := charts L p q (IsLocalRing.closedPoint L)
    rw [ht] at hu
    change u (IsLocalRing.closedPoint L) ∈ U at hu
    exact ⟨U, by simpa [u] using hu, hf⟩
  let U : pairOpenSource.left → pairOpenSource.left.Opens := fun x => (neighborhoods x).choose
  apply unique_actual_addition_of_local_values U
  · apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (neighborhoods x).choose_spec.1⟩
  · exact fun x => (neighborhoods x).choose_spec.2

end Q473.Legendre473