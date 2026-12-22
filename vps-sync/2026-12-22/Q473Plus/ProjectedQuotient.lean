import Q473Plus.PullbackOfCharts
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus
variable {E K : Type} [Field E] [Field K] [NumberField E] [NumberField K] [Algebra E K]
variable {G X : Type} [Group G] [MulAction G X] [MulAction (Field.absoluteGaloisGroup K) X]
local notation "L" => AlgebraicClosure K
local notation "Ω" => Spec (CommRingCat.of L)
noncomputable def projectedQuotient (A : AbelianVariety E)
    {S U V : Scheme} (x : Spec (CommRingCat.of E) ⟶ S) (π : U ⟶ V) (t : V ⟶ S)
    (f : A.obj.left ⟶ V) (h : IsPullback f A.obj.hom t x)
    (a : X ≃ {z : Ω ⟶ U // z ≫ π ≫ t =
      Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap E K))) ≫ x})
    (z : X) : A.Points :=
  (canonical_family_cut A x t f h K).symm
    ⟨(a z).val ≫ π,by rw [Category.assoc]; exact (a z).property⟩

theorem projectedQuotient_commutes (A : AbelianVariety E)
    {S U V : Scheme} (x : Spec (CommRingCat.of E) ⟶ S) (π : U ⟶ V) (t : V ⟶ S)
    (f : A.obj.left ⟶ V) (h : IsPullback f A.obj.hom t x)
    (a : X ≃ {z : Ω ⟶ U // z ≫ π ≫ t =
      Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap E K))) ≫ x})
    (z : X) : (a z).val ≫ π =
      (canonical_family_cut A x t f h K (projectedQuotient A x π t f h a z)).val := by
  unfold projectedQuotient
  rw [Equiv.apply_symm_apply]

theorem projectedQuotient_orbit {A : AbelianVariety E}
    {S U V : Scheme} (x : Spec (CommRingCat.of E) ⟶ S) (π : U ⟶ V) (t : V ⟶ S)
    (f : A.obj.left ⟶ V) (h : IsPullback f A.obj.hom t x)
    [MulAction G (Ω ⟶ U)]
    (localCharts : ∀ y : V, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
      (_ : Algebra.FiniteType ℚ R) (σ : G →* (R ≃ₐ[ℚ] R))
      (i : Spec (CommRingCat.of R) ⟶ U)
      (j : Spec (CommRingCat.of (invariantAlgebra σ)) ⟶ V)
      (_ : IsOpenImmersion i) (_ : IsOpenImmersion j),
      y ∈ Set.range j ∧
      IsPullback i (Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom)) π j ∧
      ∀ (g : G) (z : Ω ⟶ Spec (CommRingCat.of R)), g • (z ≫ i) =
        (z ≫ Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom)) ≫ i)
    (a : X ≃ {z : Ω ⟶ U // z ≫ π ≫ t =
      Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap E K))) ≫ x})
    (move : ∀ (g : G) z, (a (g • z)).val = g • (a z).val)
    (gal : ∀ (s : Field.absoluteGaloisGroup K) z, (a (s • z)).val =
      Spec.map (CommRingCat.ofHom (show L ≃ₐ[K] L from s).toRingEquiv.toRingHom) ≫ (a z).val) :
    PullbackOrbit G K A (projectedQuotient A x π t f h a) :=
  PullbackOrbit.of_charts x π t f h localCharts a
    (projectedQuotient_commutes A x π t f h a) move gal
end Q473Plus
