import Colon06
import Inj05
import ChartColon

open AlgebraicGeometry
namespace Cartier473

theorem localized_colon09 {R S : Type*} [CommRing R] [CommRing S]
    (J : Ideal R) (h : R) (hc : {x : R | h * x ∈ J} = (J : Set R))
    (M : Submonoid (R ⧸ J)) [Algebra (R ⧸ J) S] [IsLocalization M S] :
    let q := (algebraMap (R ⧸ J) S).comp (Ideal.Quotient.mk J)
    {x : R | h * x ∈ RingHom.ker q} = (RingHom.ker q : Set R) := by
  dsimp only
  apply colon06
  exact chart_regular_localization M S (Ideal.Quotient.mk J h)
    ((chart_colon_eq_iff_injective J h).mp hc)

theorem chart_injective09 {X : Scheme.{0}} (U : X.affineOpens)
    {R : Type*} [CommRing R] (q : R →+* Γ(X, U.1))
    (surj : Function.Surjective q) (h : R) :
    {x : R | h * x ∈ RingHom.ker q} = (RingHom.ker q : Set R) ↔
    Function.Injective (fun t : Γ(X, U.1) => q h * t) :=
  ⟨local05 q surj h, colon06 q h⟩

theorem chart_stalks09 {X : Scheme.{0}} (U : X.affineOpens)
    {R : Type*} [CommRing R] (q : R →+* Γ(X, U.1))
    (surj : Function.Surjective q) (h : R) :
    {x : R | h * x ∈ RingHom.ker q} = (RingHom.ker q : Set R) ↔
    ∀ (x : X) (hx : x ∈ U.1), Function.Injective
      (fun t : X.presheaf.stalk x => X.presheaf.germ U.1 x hx (q h) * t) :=
  (chart_injective09 U q surj h).trans (affine_inj_iff05 U (q h))

theorem overlap_unit09 {S : Type*} [CommRing S] (a b : S) (u : Sˣ)
    (eq : b = (u : S) * a) :
    Function.Injective (fun t : S => a * t) ↔
    Function.Injective (fun t : S => b * t) := by
  subst b
  constructor
  · intro ha x y hxy
    apply ha
    change (u : S) * a * x = (u : S) * a * y at hxy
    rw [mul_assoc, mul_assoc] at hxy
    exact u.isUnit.mul_right_inj.mp hxy
  · intro hb x y hxy
    apply hb
    change (u : S) * a * x = (u : S) * a * y
    rw [mul_assoc, mul_assoc]
    exact congrArg (fun z : S => (u : S) * z) hxy

end Cartier473
