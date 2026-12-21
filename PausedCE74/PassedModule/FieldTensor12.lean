import FieldOrig12
import PairChange12

namespace Q473Plus.Lie.Primes
open scoped TensorProduct
open Matrix

theorem fieldTensor12 {F T J R : Type} [Field F] [CharZero F]
    [AddCommGroup T] [Fintype J] [DecidableEq J] [AddCommGroup R] {n : ℕ}
    (bZ cZ : Module.Basis (Fin n) ℤ T) (rZ : Module.Basis J ℤ R)
    (U : J → Module.End ℤ T)
    (E : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (geom : ∀ s, LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U s).baseChange ℂ) ∈ E) :
    let B := bZ.baseChange F
    let C := cZ.baseChange F
    let ρ := (rZ.baseChange F).constr F (fun s => (U s).baseChange F)
    let P := LinearMap.toMatrix B C (LinearMap.id : F ⊗[ℤ] T →ₗ[F] F ⊗[ℤ] T)
    let Q := LinearMap.toMatrix C B (LinearMap.id : F ⊗[ℤ] T →ₗ[F] F ⊗[ℤ] T)
    let A := Set.range (fun x => LinearMap.toMatrix C C (ρ x))
    (∀ i j, B.toMatrix C i j = ((bZ.toMatrix cZ i j : ℤ) : F)) ∧
    Q * P = 1 ∧
    (∀ z ∈ A, ∃ c : J → F,
      Q * z * P = ∑ s, c s • (LinearMap.toMatrix bZ bZ (U s)).map (Int.castRingHom F)) ∧
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : F →+* L),
      Function.Injective j ∧
      (∀ a : ℚ, j (algebraMap ℚ F a) = f (algebraMap ℚ ℂ a)) ∧
      ∀ z ∈ A, j.mapMatrix (Q * z * P) ∈
        Submodule.span L (f.mapMatrix '' (E : Set (Matrix (Fin n) (Fin n) ℂ))) := by
  intro B C ρ P Q A
  refine ⟨betti_change_entry12 bZ cZ F, ?_⟩
  refine fieldOrig12 bZ U ρ (rZ.baseChange F) B C
    (TensorProduct.mk ℤ F T 1) ?_ ?_
    (bZ.baseChange ℂ) (TensorProduct.mk ℤ ℂ T 1) ?_
    (fun s => (U s).baseChange ℂ) ?_ E geom
  · intro a
    change (1 : F) ⊗ₜ[ℤ] bZ a = (bZ.baseChange F) a
    rw [Module.Basis.baseChange_apply]
  · intro s x
    change ρ ((rZ.baseChange F) s) ((1 : F) ⊗ₜ[ℤ] x) = (1 : F) ⊗ₜ[ℤ] U s x
    dsimp only [ρ]
    rw [Module.Basis.constr_basis, LinearMap.baseChange_tmul]
  · intro a
    change (1 : ℂ) ⊗ₜ[ℤ] bZ a = (bZ.baseChange ℂ) a
    rw [Module.Basis.baseChange_apply]
  · intro s x
    change (U s).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℤ] x) = (1 : ℂ) ⊗ₜ[ℤ] U s x
    rw [LinearMap.baseChange_tmul]

end Q473Plus.Lie.Primes

