import Mathlib
namespace Q473Plus.Effect.Payload
open KaehlerDifferential
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

theorem fraction_section (F : Type) [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F]
    (q : (Fin n → R) →ₗ[R] KaehlerDifferential K R)
    (t : KaehlerDifferential K R →ₗ[R] (Fin n → R)) (sec : q.comp t = LinearMap.id) :
    ∃ (q' : (Fin n → F) →ₗ[F] KaehlerDifferential K F)
      (t' : KaehlerDifferential K F →ₗ[F] (Fin n → F)),
      q'.comp t' = LinearMap.id ∧
      (∀ v, q' (fun i => algebraMap R F (v i)) = KaehlerDifferential.map K K R F (q v)) ∧
      ∀ w i, t' (KaehlerDifferential.map K K R F w) i = algebraMap R F (t w i) := by
  let f := KaehlerDifferential.map K K R F
  let g : (Fin n → R) →ₗ[R] (Fin n → F) :=
    LinearMap.pi fun i => (Algebra.linearMap R F).comp (LinearMap.proj i)
  have : IsLocalizedModule (nonZeroDivisors R) g :=
    IsLocalizedModule.pi (nonZeroDivisors R) (M := fun _ : Fin n => R)
      (M' := fun _ => F) (fun _ => Algebra.linearMap R F)
  let q' := IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) g f F q
  let t' := IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) f g F t
  have hq (v) : q' (g v) = f (q v) := by simp [q']
  have ht (w) : t' (f w) = g (t w) := by simp [t']
  refine ⟨q', t', ?_, hq, fun w i => congrFun (ht w) i⟩
  apply LinearMap.restrictScalars_injective R
  apply IsLocalizedModule.linearMap_ext (nonZeroDivisors R) f f
  apply LinearMap.ext
  intro w
  change q' (t' (f w)) = f w
  rw [ht, hq, show q (t w) = w from LinearMap.congr_fun sec w]
theorem fraction_differential_map (F : Type) [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F]
    (t : KaehlerDifferential K R →ₗ[R] (Fin n → R)) :
    ∃ t' : KaehlerDifferential K F →ₗ[F] (Fin n → F), ∀ x i,
      t' (D K F (algebraMap R F x)) i = algebraMap R F (t (D K R x) i) := by
  let f := KaehlerDifferential.map K K R F
  let g : (Fin n → R) →ₗ[R] (Fin n → F) :=
    LinearMap.pi fun i => (Algebra.linearMap R F).comp (LinearMap.proj i)
  have : IsLocalizedModule (nonZeroDivisors R) g :=
    IsLocalizedModule.pi (nonZeroDivisors R) (M := fun _ : Fin n => R)
      (M' := fun _ => F) (fun _ => Algebra.linearMap R F)
  let t' := IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) f g F t
  have ht (w) : t' (f w) = g (t w) := by simp [t']
  refine ⟨t', fun x i => ?_⟩
  rw [← map_D K K R F]
  exact congrFun (ht (D K R x)) i
end
end Q473Plus.Effect.Payload
