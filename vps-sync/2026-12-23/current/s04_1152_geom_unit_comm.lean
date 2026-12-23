import Mathlib
namespace Q473.GeomUnit1152
-- Local copies of the original Cartier473 reducedness lemmas.

open scoped TensorProduct


theorem reduced_of_etale (R A : Type*) [CommRing R] [IsDomain R] [CommRing A]
    [Algebra R A] [Algebra.Etale R A] : IsReduced A := by
  letI : IsReduced (FractionRing R ⊗[R] A) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing R) _
  let f : A →ₐ[R] FractionRing R ⊗[R] A := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f := by
    exact Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R (FractionRing R))
  constructor
  intro x hx
  exact hf ((hx.map f).eq_zero.trans (map_zero f).symm)



theorem reduced_of_standard (R A : Type*) [CommRing R] [IsDomain R] [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] : IsReduced A := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro J hJ
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := J)
  letI := reduced_of_etale (MvPolynomial (Fin n) R) (Localization.Away f)
  have hz := (hx.map (algebraMap A (Localization.Away f))).eq_zero
  apply (IsLocalization.map_eq_zero_iff J.primeCompl (Localization.AtPrime J) x).mpr
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
    (Localization.Away f) x).mp hz
  exact ⟨⟨s.val, (Submonoid.powers_le.mpr (show f ∈ J.primeCompl from hf)) s.property⟩, hs⟩


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


universe u

set_option backward.isDefEq.respectTransparency.types false in
theorem reduced_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨U, _, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  haveI : Nonempty U := ⟨⟨f x, e hx⟩⟩
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  haveI : Algebra.IsStandardSmooth Γ(Y, U) Γ(X, V) := hs
  haveI : _root_.IsReduced Γ(X, V) := reduced_of_standard Γ(Y, U) Γ(X, V)
  haveI : AlgebraicGeometry.IsReduced V := isReduced_of_isOpenImmersion hV.isoSpec.hom
  exact isReduced_of_injective (V.ι.stalkMap ⟨x, hx⟩).hom
    (asIso (V.ι.stalkMap ⟨x, hx⟩)).commRingCatIsoToRingEquiv.injective

section
-- GeometricIso and HilbertPointEquality, localized to this file.
variable {X Y : Scheme.{u}}

theorem geometric_surjective (f : X ⟶ Y)
    (surj : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Surjective (fun g : Spec (.of K) ⟶ X => g ≫ f)) : Surjective f := by
  constructor
  intro y
  let K := AlgebraicClosure (Y.residueField y)
  let π := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K))
  obtain ⟨g,hg⟩ := surj K (π ≫ Y.fromSpecResidueField y)
  let x : ↥(Spec (CommRingCat.of K)) := IsLocalRing.closedPoint K
  refine ⟨g x,?_⟩
  change g ≫ f = π ≫ Y.fromSpecResidueField y at hg
  change (g ≫ f) x = y
  rw [hg]
  exact Scheme.fromSpecResidueField_apply (X := Y) y (π x)
end
theorem hilbertPointEquality {X Y S : Scheme.{0}} [IsReduced X]
    (p : Y ⟶ S) [IsSeparated p] (f g : X ⟶ Y) (base : f ≫ p = g ≫ p)
    (points : ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ X),
      x ≫ f = x ≫ g) : f = g := by
  let pair := pullback.lift f g base
  let i := pullback.fst pair (pullback.diagonal p)
  haveI : Surjective i := by
    apply geometric_surjective
    intro L _ _ x
    have hx : x ≫ pair = (x ≫ f) ≫ pullback.diagonal p := by
      apply pullback.hom_ext
      · simp [pair]
      · simp [pair, points L x]
    exact ⟨pullback.lift x (x ≫ f) hx, pullback.lift_fst _ _ _⟩
  haveI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  apply (cancel_epi i).mp
  have h := pullback.condition (f := pair) (g := pullback.diagonal p)
  have hf := congrArg (fun a => a ≫ pullback.fst p p) h
  have hg := congrArg (fun a => a ≫ pullback.snd p p) h
  simp [pair] at hf hg
  exact hf.trans hg.symm

noncomputable section
variable {K : Type} [Field K] {A G : Scheme.{0}} (p : A ⟶ Spec (.of K))
  (u : G ≅ pullback p p) (c : G ⟶ A) (e : Spec (.of K) ⟶ A)

def Laws {T : Scheme.{0}} (b : T ⟶ Spec (.of K)) : Prop :=
  (∀ (x y : T ⟶ A) (hx : x ≫ p = b) (hy : y ≫ p = b),
    pullback.lift x y (hx.trans hy.symm) ≫ (u.inv ≫ c) =
    pullback.lift y x (hy.trans hx.symm) ≫ (u.inv ≫ c)) ∧
  (∀ (x : T ⟶ A) (hx : x ≫ p = b) (he : e ≫ p = 𝟙 _),
    pullback.lift (b ≫ e) x (by rw [Category.assoc, he, Category.comp_id, hx]) ≫
      (u.inv ≫ c) = x)

theorem extend [Smooth p] [IsSeparated p]
    (hc : c ≫ p = u.hom ≫ pullback.fst p p ≫ p) (he : e ≫ p = 𝟙 _)
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Laws p u c e (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {T : Scheme.{0}} (b : T ⟶ Spec (.of K)) :
    Laws p u c e b ∧
    ∀ (x : T ⟶ A) (hx : x ≫ p = b),
      pullback.lift x (b ≫ e) (by rw [Category.assoc, he, Category.comp_id, hx]) ≫
        (u.inv ≫ c) = x := by
  have all (L : Type) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ Spec (.of K)) :
      Laws p u c e s := by
    letI := (Spec.preimage s).hom.toAlgebra
    have hs : s = Spec.map (CommRingCat.ofHom (algebraMap K L)) := (Spec.map_preimage s).symm
    rw [hs]
    exact geo L
  let m := u.inv ≫ c
  have hm : m ≫ p = pullback.fst p p ≫ p := by simp [m, hc]
  haveI : AlgebraicGeometry.IsReduced A := reduced_of_smooth p
  haveI : AlgebraicGeometry.IsReduced (pullback p p) :=
    reduced_of_smooth (pullback.fst p p ≫ p)
  let swap := pullback.lift (pullback.snd p p) (pullback.fst p p)
    (pullback.condition (f := p) (g := p)).symm
  have symm : m = swap ≫ m := by
    apply hilbertPointEquality p
    · simp only [Category.assoc, hm, swap, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.condition]
    intro L _ _ z
    have hz : (z ≫ pullback.snd p p) ≫ p = (z ≫ pullback.fst p p) ≫ p := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have h := (all L ((z ≫ pullback.fst p p) ≫ p)).1
      (z ≫ pullback.fst p p) (z ≫ pullback.snd p p) rfl hz
    have a : pullback.lift (z ≫ pullback.fst p p) (z ≫ pullback.snd p p) hz.symm = z := by
      apply pullback.hom_ext <;> simp
    have d : pullback.lift (z ≫ pullback.snd p p) (z ≫ pullback.fst p p) hz = z ≫ swap := by
      apply pullback.hom_ext <;> simp [swap]
    rw [a, d, Category.assoc] at h
    exact h
  let ins := pullback.lift (f := p) (g := p) (p ≫ e) (𝟙 A) (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])
  have unit : ins ≫ m = 𝟙 A := by
    apply hilbertPointEquality p
    · simp only [Category.assoc, hm, ins, pullback.lift_fst_assoc, he, Category.comp_id, Category.id_comp]
    intro L _ _ z
    have h := (all L (z ≫ p)).2 z rfl he
    rw [← Category.assoc, Category.comp_id]
    refine Eq.trans ?_ h
    apply congrArg (fun k => k ≫ m)
    apply pullback.hom_ext <;> simp [ins]
  have laws : Laws p u c e b := by
    constructor
    · intro x y hx hy
      change _ ≫ m = _ ≫ m
      calc
        _ = pullback.lift x y (hx.trans hy.symm) ≫ swap ≫ m :=
          congrArg (fun k => pullback.lift x y (hx.trans hy.symm) ≫ k) symm
        _ = _ := by
          rw [← Category.assoc]
          apply congrArg (fun k => k ≫ m)
          apply pullback.hom_ext <;> simp [swap]
    · intro x hx _
      have a : pullback.lift (b ≫ e) x (by rw [Category.assoc, he, Category.comp_id, hx]) =
          x ≫ ins := by
        apply pullback.hom_ext
        · simp only [Category.assoc, ins, pullback.lift_fst]
          rw [← Category.assoc, hx]
        · simp [ins]
      rw [a, Category.assoc]
      exact (congrArg (fun k => x ≫ k) unit).trans (Category.comp_id x)
  refine ⟨laws, ?_⟩
  intro x hx
  have hb : (b ≫ e) ≫ p = b := by rw [Category.assoc, he, Category.comp_id]
  exact (laws.1 x (b ≫ e) hx hb).trans (laws.2 x hx he)

end
end Q473.GeomUnit1152
