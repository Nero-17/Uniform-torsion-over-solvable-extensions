import Q473Plus.ProjectedQuotient
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus
variable {E K : Type} [Field E] [Field K] [NumberField E] [NumberField K] [Algebra E K]
variable {G X : Type} [Group G] [MulAction G X] [MulAction (Field.absoluteGaloisGroup K) X]
local notation "L" => AlgebraicClosure K
local notation "Ω" => Spec (CommRingCat.of L)

structure QuotientFamily (G : Type) [Group G] (K : Type) [Field K] {E : Type} [Field E]
    (A : AbelianVariety E) where
  S : Scheme
  U : Scheme
  V : Scheme
  x : Spec (CommRingCat.of E) ⟶ S
  π : U ⟶ V
  t : V ⟶ S
  f : A.obj.left ⟶ V
  h : IsPullback f A.obj.hom t x
  action : MulAction G (Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ U)
  charts : let _ := action
           ∀ y : V, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
      (_ : Algebra.FiniteType ℚ R) (σ : G →* (R ≃ₐ[ℚ] R))
      (i : Spec (CommRingCat.of R) ⟶ U)
      (j : Spec (CommRingCat.of (invariantAlgebra σ)) ⟶ V)
      (_ : IsOpenImmersion i) (_ : IsOpenImmersion j),
      y ∈ Set.range j ∧
      IsPullback i (Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom)) π j ∧
      ∀ (g : G) (z : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ Spec (CommRingCat.of R)), g • (z ≫ i) =
        (z ≫ Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom)) ≫ i

namespace QuotientFamily
variable {A : AbelianVariety E} (D : QuotientFamily G K A)
abbrev Upper := {z : Ω ⟶ D.U // z ≫ D.π ≫ D.t =
      Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap E K))) ≫ D.x}
noncomputable def quotient : D.Upper → A.Points :=
  projectedQuotient A D.x D.π D.t D.f D.h (Equiv.refl _)

theorem orbit [MulAction G D.Upper] [MulAction (Field.absoluteGaloisGroup K) D.Upper]
    (move : let _ := D.action
            ∀ (g : G) (z : D.Upper), (g • z).val = g • z.val)
    (gal : ∀ (s : Field.absoluteGaloisGroup K) (z : D.Upper), (s • z).val =
      Spec.map (CommRingCat.ofHom (show L ≃ₐ[K] L from s).toRingEquiv.toRingHom) ≫ z.val) :
    PullbackOrbit G K A D.quotient := by
  let _ := D.action
  exact projectedQuotient_orbit D.x D.π D.t D.f D.h D.charts (Equiv.refl _) move gal
end QuotientFamily
end Q473Plus
