import Legendre473GlueScheme
import Legendre473BaseEval

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [Algebra ℚ K]

theorem chartLift_of_factor {b : Bool}
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Chart b)))
    (hg : (g ≫ legendreIn b) ≫ legendreToBase =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ K))) :
    ∃ f : Chart b →ₐ[ℚ] K, Spec.map (CommRingCat.ofHom f.toRingHom) = g := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective g
  rw [Category.assoc, legendreIn_toBase, ← Spec.map_comp] at hg
  have he := Spec.map_injective hg
  let f : Chart b →ₐ[ℚ] K := { φ.hom with
    commutes' := fun r => congrArg (fun ψ : CommRingCat.of ℚ ⟶ CommRingCat.of K =>
      ψ.hom r) he }
  exact ⟨f,rfl⟩

theorem chartSection_injective (b : Bool) :
    Function.Injective (fun f : Chart b →ₐ[ℚ] K =>
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreIn b) := by
  intro f g he
  have h := Spec.map_injective ((cancel_mono (legendreIn b)).mp he)
  exact AlgHom.ext fun t => congrArg
    (fun ψ : CommRingCat.of (Chart b) ⟶ CommRingCat.of K => ψ.hom t) h

def infinityEval (K : Type) [Field K] [Algebra ℚ K] : Chart true →ₐ[ℚ] K :=
  chartEval true 0 0 (by simp [equation])

theorem infinityEval_unique (f : Chart true →ₐ[ℚ] K) (hx : f (x true) = 0) :
    f = infinityEval K := by
  have h := congrArg f (chart_equation true)
  have hy : f (y true) ^ 2 = 0 := by
    unfold x at hx
    unfold y
    simpa [equation, hx] using h
  exact chartEval_unique true 0 0 _ f hx (sq_eq_zero_iff.mp hy)

end Q473.Legendre473
