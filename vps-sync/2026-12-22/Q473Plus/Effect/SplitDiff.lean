import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski
namespace Q473Plus.Effect.Degree
open TensorProduct IsLocalRing KaehlerDifferential
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
theorem split_differentials (K L A : Type) [Field K] [Field L] [CharZero L]
    [CommRing A] [IsLocalRing A] [Algebra K L] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] [Algebra.EssFiniteType K L] [Algebra.EssFiniteType K A]
    [Algebra.FormallySmooth K A] :
    ∃ r : Ω[A⁄K] →ₗ[A] (A ⊗[L] Ω[L⁄K]), r.comp (mapBaseChange K L A) = LinearMap.id := by
  have : Module.Free A Ω[A⁄K] := Module.free_of_flat_of_isLocalRing
  apply (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).mpr
  let E := ResidueField A
  have : Algebra.EssFiniteType L A := Algebra.EssFiniteType.of_comp K L A
  have : Algebra.EssFiniteType L E := Algebra.EssFiniteType.of_surjective
    (IsScalarTower.toAlgHom L A E) residue_surjective
  have hi : Function.Injective (mapBaseChange K L E) := by
    apply (LinearMap.injective_iff_eq_zero_of_exact (Algebra.H1Cotangent.exact_δ_mapBaseChange K L E)).mpr
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  let e := AlgebraTensorModule.cancelBaseChange L A E E Ω[L⁄K]
  have he : (mapBaseChange K A E) ∘ₗ ((mapBaseChange K L A).baseChange E) ∘ₗ
      e.symm.toLinearMap = mapBaseChange K L E := by
    ext
    simp [e, mapBaseChange_tmul, map_D, ← IsScalarTower.algebraMap_apply]
  rw [← he] at hi
  intro x y h
  apply e.injective
  apply hi
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact congrArg (mapBaseChange K A E) h
#print axioms split_differentials

