import s09_2267_order_span
import s09_2267_integral_order

namespace Q473.ProjectOrder2267
open scoped TensorProduct
open Matrix Q473.OrderSpan

variable {O V E R : Type} [CommRing O] [IsDomain O]
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra O V]
  [Field E] [Algebra O E] [Algebra V E] [IsScalarTower O V E] [IsFractionRing V E]
  [Ring R] [Algebra O R] [Module.Free O R] [Module.Finite O R]
  {n : ℕ} {d : Fin n → ℕ}

theorem project_order (φ : (E ⊗[O] R) ≃ₐ[E]
    (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) E)) (i : Fin n) :
    ∃ f : (V ⊗[O] R) →ₐ[V] Matrix (Fin (d i)) (Fin (d i)) E,
      (∀ c : V, ∀ r : R, f (c ⊗ₜ[O] r) = c • φ ((1 : E) ⊗ₜ[O] r) i) ∧
      Module.Finite V f.range ∧ (lattice f.range).FG ∧
      (∀ j, Pi.single j (1 : E) ∈ lattice f.range) ∧
      (∀ A ∈ f.range, ∀ v ∈ lattice f.range, A *ᵥ v ∈ lattice f.range) ∧
      ∃ P Q : Matrix (Fin (d i)) (Fin (d i)) E, Q * P = 1 ∧ P * Q = 1 ∧
        ∀ A ∈ f.range, ∀ j k, (P * A * Q) j k ∈ Set.range (algebraMap V E) := by
  let M := Matrix (Fin (d i)) (Fin (d i)) E
  let ev : (∀ j : Fin n, Matrix (Fin (d j)) (Fin (d j)) E) →ₐ[E] M :=
    { toFun := fun x => x i
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let g : R →ₐ[O] M := ((ev.comp φ.toAlgHom).restrictScalars O).comp
    (Algebra.TensorProduct.includeRight : R →ₐ[O] E ⊗[O] R)
  let f : (V ⊗[O] R) →ₐ[V] M :=
    Algebra.TensorProduct.lift (Algebra.ofId V M) g (fun x y => Algebra.commutes x (g y))
  have pure (c : V) (r : R) :
      f (c ⊗ₜ[O] r) = c • φ ((1 : E) ⊗ₜ[O] r) i := by
    change algebraMap V M c * g r = c • g r
    exact (Algebra.smul_def c (g r)).symm
  let h : (V ⊗[O] R) →ₗ[V] f.range :=
    f.toLinearMap.codRestrict f.range.toSubmodule (fun x => ⟨x, rfl⟩)
  have surj : Function.Surjective h := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, Subtype.ext rfl⟩
  letI : Module.Finite V f.range := Module.Finite.of_surjective h surj
  obtain ⟨fg, _, stable⟩ := lattice_properties f.range
  have full (j : Fin (d i)) : Pi.single j (1 : E) ∈ lattice f.range := by
    have hj : columnMap f.range j 1 ∈ lattice f.range :=
      Submodule.subset_span ⟨j, 1, rfl⟩
    change (1 : Matrix (Fin (d i)) (Fin (d i)) E) *ᵥ Pi.single j 1 ∈ lattice f.range at hj
    rwa [Matrix.one_mulVec] at hj
  obtain ⟨P,Q,hqp,hpq,_,criterion⟩ :=
    Q473Plus.Lie.Nearby.integral_order_2267 (lattice f.range) fg full
  exact ⟨f,pure,inferInstance,fg,full,stable,P,Q,hqp,hpq,
    fun A hA => (criterion A).mp (stable A hA)⟩

end Q473.ProjectOrder2267
