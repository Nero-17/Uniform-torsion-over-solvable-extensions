import Q473Plus.Effect.GeometricReturn
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {K R L : Type} [Field K] [CommRing R] [Algebra K R]
  [Field L] [Algebra K L] (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

noncomputable def patchOpen (w : R) : Set X := j '' (PrimeSpectrum.basicOpen w : Set (PrimeSpectrum R))

theorem patch_open (w : R) : IsOpen (patchOpen j w) :=
  j.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen w).isOpen

theorem basic_value (v : R →ₐ[K] L) (w : R) :
    Spec.map (CommRingCat.ofHom v.toRingHom) (IsLocalRing.closedPoint L) ∈
      PrimeSpectrum.basicOpen w ↔ v w ≠ 0 := by
  change v w ∉ IsLocalRing.maximalIdeal L ↔ _
  change v w ∉ nonunits L ↔ _
  simp [isUnit_iff_ne_zero]

theorem patch_value_iff (v : R →ₐ[K] L) (w : R) :
    (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j) (IsLocalRing.closedPoint L) ∈
      patchOpen j w ↔ v w ≠ 0 := by
  rw [← basic_value v w]
  constructor
  · rintro ⟨a,ha,e⟩
    exact (j.isOpenEmbedding.injective e) ▸ ha
  · exact fun h => ⟨_,h,rfl⟩

theorem patch_factor (hbase : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (x : Spec (CommRingCat.of L) ⟶ X)
    (hx : x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (w : R) (hw : x (IsLocalRing.closedPoint L) ∈ patchOpen j w) :
    ∃ v : R →ₐ[K] L, Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j = x ∧ v w ≠ 0 := by
  have sub : Set.range x ⊆ Set.range j := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨a,_,e⟩ := hw
    exact ⟨a,e.trans (congrArg (fun z => x z) (Subsingleton.elim _ _))⟩
  let y := IsOpenImmersion.lift j x sub
  have e : y ≫ j = x := IsOpenImmersion.lift_fac j x sub
  let f := Spec.preimage y
  have he : CommRingCat.ofHom (algebraMap K R) ≫ f = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp,show Spec.map f = y from Spec.map_preimage _,← hbase,← Category.assoc,e,hx]
  let v : R →ₐ[K] L := ⟨f.hom,fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a⟩
  have ev : Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j = x := by
    change Spec.map f ≫ j = x
    rw [show Spec.map f = y from Spec.map_preimage _,e]
  exact ⟨v,ev,(patch_value_iff j v w).mp (ev.symm ▸ hw)⟩
end Q473Plus.Effect.Payload
