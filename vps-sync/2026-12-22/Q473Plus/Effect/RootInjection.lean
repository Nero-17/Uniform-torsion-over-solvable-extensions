import Mathlib
namespace Q473Plus.Effect
open Polynomial
variable {R K C : Type} [CommRing R] [IsDomain R] [Field K] [Field C]
  [Algebra R K] [IsFractionRing R K] [Algebra R C] [Algebra K C] [IsScalarTower R K C]

theorem adjoinRoot_injective (p : R[X]) (hp : p.Monic) (z : C)
    (hm : p.map (algebraMap R K) = minpoly K z)
    (φ : AdjoinRoot p →ₐ[R] C) (hz : φ (AdjoinRoot.root p) = z) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hp]
  apply Polynomial.map_injective _ (IsFractionRing.injective R K)
  rw [map_modByMonic _ hp, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hp.map _), hm]
  apply minpoly.dvd
  rw [aeval_map_algebraMap, ← hz, aeval_algHom_apply, AdjoinRoot.aeval_eq]
  exact hx

theorem adjoinRoot_embedding (p : R[X]) (hp : p.Monic) (z : C)
    (hm : p.map (algebraMap R K) = minpoly K z) :
    ∃ φ : AdjoinRoot p →ₐ[R] C, Function.Injective φ ∧ φ (AdjoinRoot.root p) = z := by
  have h : p.eval₂ (algebraMap R C) z = 0 := by
    change aeval z p = 0
    rw [← aeval_map_algebraMap K z p, hm, minpoly.aeval]
  let φ : AdjoinRoot p →ₐ[R] C :=
    { AdjoinRoot.lift (algebraMap R C) z h with
      commutes' := fun r => DFunLike.congr_fun (AdjoinRoot.lift_comp_of h) r }
  have hz : φ (AdjoinRoot.root p) = z := AdjoinRoot.lift_root h
  exact ⟨φ,adjoinRoot_injective p hp z hm φ hz,hz⟩
#print axioms adjoinRoot_embedding
end Q473Plus.Effect
