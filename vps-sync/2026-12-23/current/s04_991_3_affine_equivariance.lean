import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
universe u
noncomputable section
namespace Q473.CE74.AffineEquivariance991

variable (k R K : Type u) [Field k] [CommRing R] [Field K]
  [Algebra k R] [Algebra k K]

abbrev X := pullback (Spec.algebraMap k R) (Spec.algebraMap k K)
abbrev q : X k R K ⟶ Spec (CommRingCat.of R) := pullback.fst _ _
abbrev t : X k R K ⟶ Spec (CommRingCat.of K) := pullback.snd _ _

variable {k K} (σ : K ≃ₐ[k] K)

def a := Spec.map (CommRingCat.ofHom σ.symm.toAlgHom.toRingHom)

theorem a_over : a σ ≫ Spec.algebraMap k K = Spec.algebraMap k K := by
  unfold a Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext r
  exact σ.symm.commutes r

def uMap : X k R K ⟶ X k R K :=
  pullback.lift (q k R K) (t k R K ≫ a σ) (by
    rw [Category.assoc, a_over]
    exact pullback.condition)

@[reassoc] theorem u_fst : uMap R σ ≫ q k R K = q k R K :=
  pullback.lift_fst _ _ _

@[reassoc] theorem u_snd : uMap R σ ≫ t k R K = t k R K ≫ a σ :=
  pullback.lift_snd _ _ _

def twist : R ⊗[k] K →+* R ⊗[k] K :=
  (Algebra.TensorProduct.map (AlgHom.id k R) σ.symm.toAlgHom).toRingHom

theorem equivariant :
    (pullbackSpecIso k R K).inv ≫ uMap R σ =
      Spec.map (CommRingCat.ofHom (twist R σ)) ≫ (pullbackSpecIso k R K).inv := by
  apply pullback.hom_ext
  · simp only [uMap, q, Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst,
      ← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    change r ⊗ₜ[k] (1 : K) = Algebra.TensorProduct.map (AlgHom.id k R)
      σ.symm.toAlgHom (r ⊗ₜ[k] (1 : K))
    rw [Algebra.TensorProduct.map_tmul, map_one] <;> rfl
  · simp only [uMap, t, a, Category.assoc, pullback.lift_snd,
      pullbackSpecIso_inv_snd_assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    apply congrArg Spec.map
    ext y
    change (1 : R) ⊗ₜ[k] σ.symm y = Algebra.TensorProduct.map (AlgHom.id k R)
      σ.symm.toAlgHom ((1 : R) ⊗ₜ[k] y)
    rw [Algebra.TensorProduct.map_tmul, map_one] <;> rfl

theorem q_point (z : PrimeSpectrum (R ⊗[k] K)) :
    q k R K ((pullbackSpecIso k R K).inv z) =
      PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom :
        R →+* R ⊗[k] K) z := by
  exact congrArg (fun f : Spec (CommRingCat.of (R ⊗[k] K)) ⟶ Spec (CommRingCat.of R) =>
    f z) (pullbackSpecIso_inv_fst k R K)

theorem u_point (z : PrimeSpectrum (R ⊗[k] K)) :
    uMap R σ ((pullbackSpecIso k R K).inv z) =
      (pullbackSpecIso k R K).inv (PrimeSpectrum.comap (twist R σ) z) := by
  exact congrArg (fun f : Spec (CommRingCat.of (R ⊗[k] K)) ⟶ X k R K =>
    f z) (equivariant R σ)

end Q473.CE74.AffineEquivariance991
#print axioms Q473.CE74.AffineEquivariance991.equivariant
