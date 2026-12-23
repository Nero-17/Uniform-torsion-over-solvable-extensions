import Mathlib
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
noncomputable section
namespace Q473.CE74.Ratio889
universe u
variable {k σ : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 800000

local notation "P" => MvPolynomial σ k
local notation "H" => MvPolynomial.homogeneousSubmodule σ k

def constants : k →+* H 0 where
  toFun a := ⟨C a, isHomogeneous_C σ a⟩
  map_zero' := Subtype.ext (_root_.map_zero (MvPolynomial.C : k →+* P))
  map_one' := Subtype.ext (_root_.map_one (MvPolynomial.C : k →+* P))
  map_add' a b := Subtype.ext (_root_.map_add (MvPolynomial.C : k →+* P) a b)
  map_mul' a b := Subtype.ext (_root_.map_mul (MvPolynomial.C : k →+* P) a b)

variable (j : σ)
local notation "D" => (X j : P)
local notation "A" => HomogeneousLocalization.Away H D
local notation "S" => Localization.Away D

def ratios (i : σ) : A :=
  Away.mk H (isHomogeneous_X k j) 1 (X i) (by simpa using isHomogeneous_X k i)

def values : P →+* A :=
  eval₂Hom ((fromZeroRingHom H (Submonoid.powers D)).comp (constants (σ := σ))) (ratios j)

private theorem evalScale {R : Type u} [CommRing R] {p : P} {n : ℕ}
    (hom : p.IsHomogeneous n) (l : k →+* R) (d : R) (r : σ → R) :
    eval₂ l (d • r) p = d ^ n * eval₂ l r p := by
  simp only [eval₂_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr! 1 with x hx
  rw [hom.degree_eq_sum_deg_support hx, mul_left_comm]

theorem onto : Function.Surjective (values (k := k) j) := by
  intro a
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective H (isHomogeneous_X k j) a
  have hom : p.IsHomogeneous n := by
    change p.IsHomogeneous (n • (1 : ℕ)) at hp
    simpa using hp
  refine ⟨p, ?_⟩
  let l := algebraMap P S
  let v := algebraMap A S
  let r : σ → S := fun i => v (ratios j i)
  have hX (i : σ) : l D * r i = l (X i) := by
    change l D * Localization.mk (X i) ⟨D ^ 1, by use 1⟩ = l (X i)
    rw [mul_comm, Localization.mk_eq_mk']
    simpa [l] using IsLocalization.mk'_spec S (X i : P)
      (⟨D ^ 1, by use 1⟩ : Submonoid.powers D)
  have ev : v (values j p) = eval₂ (l.comp C) r p := by
    have he : v.comp (values j) = eval₂Hom (l.comp C) r := by
      ext b
      · change v (eval₂ ((fromZeroRingHom H (Submonoid.powers D)).comp
          (constants (σ := σ))) (ratios j) (C b)) = eval₂ (l.comp C) r (C b)
        rw [eval₂_C, eval₂_C]
        exact Localization.mk_one_eq_algebraMap (C b : P)
      · simp [values, r]
    exact DFunLike.congr_fun he p
  have scale := evalScale hom (l.comp C) (l D) r
  have same : eval₂Hom (l.comp C) (l D • r) = l := by
    ext b
    · simp
    · rw [eval₂Hom_X']
      exact hX b
  apply HomogeneousLocalization.val_injective (Submonoid.powers D)
  change v (values j p) = Localization.mk p ⟨D^n, by use n⟩
  rw [ev, Localization.mk_eq_mk', eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  change l p = _ * l (D^n)
  rw [map_pow, mul_comm, ← scale]
  exact (DFunLike.congr_fun same p).symm

local notation "U" => Proj.basicOpen H D
variable {Z : Scheme.{u}} (f : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion f]

def evaluate : P →+* Γ(Z, f ⁻¹ᵁ U) :=
  (f.app U).hom.comp ((Proj.basicOpenIsoAway H D (isHomogeneous_X k j)
    (by decide)).hom.hom.comp (values j))

theorem surjective : Function.Surjective (evaluate j f) := by
  have hu := Proj.isAffineOpen_basicOpen H D (isHomogeneous_X k j) (by decide)
  exact (f.app_surjective U hu).comp
    ((ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway H D
      (isHomogeneous_X k j) (by decide)).hom).2.comp (onto j))

theorem lift_array {ι : Type*} (s : ι → Γ(Z, f ⁻¹ᵁ U)) :
    ∃ p : ι → P, ∀ i, evaluate j f (p i) = s i :=
  ⟨fun i => (surjective j f (s i)).choose, fun i => (surjective j f (s i)).choose_spec⟩
#print axioms lift_array
end Q473.CE74.Ratio889