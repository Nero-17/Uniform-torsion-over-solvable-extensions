import Q473Plus.Effect.BaseChangeRank
import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
variable {K : Type} [Field K] {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K))

theorem curve_closed_finite [IsIntegral T] [IsProper t]
    (dim : topologicalKrullDim T = 1) (Z : Set T) (cl : IsClosed Z)
    (proper : Zᶜ.Nonempty) : Z.Finite := by
  let C : TopologicalSpace.Closeds T := ⟨Z,cl⟩
  let i := (vanishingIdeal C).subschemeι
  have hr : Set.range i = Z := by
    rw [show i = (vanishingIdeal C).subschemeι from rfl, range_subschemeι,
      coe_support_vanishingIdeal]
    rfl
  have hd : topologicalKrullDim ↥Z < 1 := by
    have drop := complement_dim_lt (r := 1) (by simpa using dim.le) cl.isOpen_compl proper
    rw [compl_compl] at drop
    simpa using drop
  have he := IsHomeomorph.topologicalKrullDim_eq _ i.isEmbedding.toHomeomorph.isHomeomorph
  rw [hr] at he
  have hn : topologicalKrullDim (vanishingIdeal C).subscheme ≤ 0 := by
    rw [he]
    by_contra! h
    exact hd.not_ge (by simpa using (ENat.WithBot.add_one_le_iff (n := 0)).mpr h)
  have : IsLocallyNoetherian (vanishingIdeal C).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (i ≫ t)
  have : IsLocallyArtinian (vanishingIdeal C).subscheme :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero hn
  have : CompactSpace (vanishingIdeal C).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (i ≫ t)
  have : Finite (vanishingIdeal C).subscheme := finite_of_compact_of_discrete
  rw [← hr]
  exact Set.finite_range i

theorem rational_eq_of_image [IsSeparated t] (x y : Spec (CommRingCat.of K) ⟶ T)
    (hx : x ≫ t = 𝟙 _) (hy : y ≫ t = 𝟙 _)
    (eq : x (IsLocalRing.closedPoint K) = y (IsLocalRing.closedPoint K)) : x = y := by
  have : IsClosedImmersion (y ≫ t) := by rw [hy]; infer_instance
  have : IsClosedImmersion y := IsClosedImmersion.of_comp y t
  obtain ⟨c,hc⟩ := closedPoint_lift y x ⟨_,eq.symm⟩
  have hc' : c = 𝟙 _ := by simpa [Category.assoc,hy] using (congrArg (fun z => z ≫ t) hc).trans hx
  simpa [hc'] using hc.symm

#print axioms curve_closed_finite
#print axioms rational_eq_of_image

theorem product_curve_count [IsIntegral T] [IsProper t]
    (dim : topologicalKrullDim T = 1) (Z : Set T) (cl : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint K) ∈ Z)
    (F : GeometricFamily K) (u : F.X ⟶ T) (cart : IsPullback u F.π t F.t)
    (b : Spec (CommRingCat.of K) ⟶ F.B) (hb : F.valid b) :
    Z.Finite ∧ Finite (F.points b) ∧ Nat.card (F.points b) ≤ Z.ncard := by
  have fin := curve_closed_finite t dim Z cl proper
  have : Finite ↥Z := fin.to_subtype
  have sectionEq (x : F.points b) : (x.val ≫ u) ≫ t = 𝟙 _ := by
    rw [Category.assoc, cart.w, ← Category.assoc, x.property.1, hb.1]
  let j : F.points b → Z := fun x => ⟨_, cover _ (sectionEq x)⟩
  have inj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply cart.hom_ext
    · exact rational_eq_of_image t _ _ (sectionEq x) (sectionEq y) (congrArg Subtype.val h)
    · exact x.property.1.trans y.property.1.symm
  exact ⟨fin, Finite.of_injective j inj, by
    simpa [Set.ncard] using Nat.card_le_card_of_injective j inj⟩
#print axioms product_curve_count
end Q473Plus.Effect.Payload.GeometricFamily
