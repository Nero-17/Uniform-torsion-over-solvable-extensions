import Q473Plus.FamilyCut
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus
variable {E K : Type} [Field E] [Field K] [NumberField E] [NumberField K] [Algebra E K]
variable {G X : Type} [Group G] [MulAction G X] [MulAction (Field.absoluteGaloisGroup K) X]
local notation "L" => AlgebraicClosure K
local notation "Ω" => Spec (CommRingCat.of L)
theorem family_orbit {A : AbelianVariety E} {q : X → A.Points}
    {S U V : Scheme} (x : Spec (CommRingCat.of E) ⟶ S) (π : U ⟶ V) (t : V ⟶ S)
    (f : A.obj.left ⟶ V) (h : IsPullback f A.obj.hom t x)
    [MulAction G (Ω ⟶ U)] (cover : SpecOrbitCover G L (fun z : Ω ⟶ U => z ≫ π))
    (a : X ≃ {z : Ω ⟶ U // z ≫ π ≫ t =
      Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap E K))) ≫ x})
    (square : ∀ z, (a z).val ≫ π = (canonical_family_cut A x t f h K (q z)).val)
    (move : ∀ (g : G) z, (a (g • z)).val = g • (a z).val)
    (gal : ∀ (s : Field.absoluteGaloisGroup K) z, (a (s • z)).val =
      Spec.map (CommRingCat.ofHom (show L ≃ₐ[K] L from s).toRingEquiv.toRingHom) ≫ (a z).val) :
    RestrictedOrbit G L q ∧
    ∀ (s : Field.absoluteGaloisGroup K) z,
      q (s • z) = (show Field.absoluteGaloisGroup E from residueRestriction E K s) • q z := by
  refine ⟨residue_cut _ x π t cover a (canonical_family_cut A x t f h K) square move,?_⟩
  intro s z
  apply (canonical_family_cut A x t f h K).injective
  apply Subtype.ext
  rw [canonical_family_cut_smul,← square,← square,gal,Category.assoc]
end Q473Plus
