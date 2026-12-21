import FieldTensor12
import FieldCompat24

namespace Q473Plus.Lie.Primes
open scoped TensorProduct

theorem fieldUnified24 {n k : ℕ} {m d : Fin n → ℕ} {T R F J : Type} [Field F] [CharZero F] [Fintype J]
    [AddCommGroup T] [Ring R]
    (bZ cZ : Module.Basis (Fin k) ℤ T) (rZ : Module.Basis J ℤ R) (U : R → Module.End ℤ T)
    (frame : ((Σ i, Fin (m i) × Fin (d i)) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ))
    (α : (ℂ ⊗[ℤ] R) →ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    (act : ∀ r v, (LinearMap.toMatrix (bZ.baseChange ℂ) (bZ.baseChange ℂ)
      ((U r).baseChange ℂ)).mulVec (frame v) =
        frame (directBlock12 m (α ((1 : ℂ) ⊗ₜ[ℤ] r)) v)) :
    let B := bZ.baseChange F
    let C := cZ.baseChange F
    let ρ := (rZ.baseChange F).constr F (fun s => (U (rZ s)).baseChange F)
    let P := LinearMap.toMatrix B C (LinearMap.id : F ⊗[ℤ] T →ₗ[F] F ⊗[ℤ] T)
    let Q := LinearMap.toMatrix C B (LinearMap.id : F ⊗[ℤ] T →ₗ[F] F ⊗[ℤ] T)
    let A := Set.range (fun x => LinearMap.toMatrix C C (ρ x))
    (∀ i j, B.toMatrix C i j = ((bZ.toMatrix cZ i j : ℤ) : F)) ∧
    Q * P = 1 ∧
    (∀ z ∈ A, ∃ c : J → F,
      Q * z * P = ∑ s, c s • (LinearMap.toMatrix bZ bZ (U (rZ s))).map (Int.castRingHom F)) ∧
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : F →+* L),
      Function.Injective j ∧
      (∀ a : ℚ, j (algebraMap ℚ F a) = f (algebraMap ℚ ℂ a)) ∧
      ∀ z ∈ A, j.mapMatrix (Q * z * P) ∈
        Submodule.span L (f.mapMatrix '' ((factorRep12 frame).range : Set (Matrix (Fin k) (Fin k) ℂ))) := by
  classical
  exact fieldTensor12 (F := F) bZ cZ rZ (fun s => U (rZ s)) (factorRep12 frame).range
    (fun s => ⟨α ((1 : ℂ) ⊗ₜ[ℤ] rZ s), fieldCompat24 bZ U frame α act (rZ s)⟩)

end Q473Plus.Lie.Primes

