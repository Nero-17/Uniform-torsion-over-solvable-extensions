import Mathlib

namespace Q473.BlockLift2276
open scoped TensorProduct

abbrev Blocks {n : ℕ} (d : Fin n → ℕ) (L : Type) :=
  ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) L

variable {O V E R : Type} [CommRing O] [IsDomain O]
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra O V]
  [Field E] [Algebra O E] [Algebra V E] [IsScalarTower O V E] [IsFractionRing V E]
  [Ring R] [Algebra O R] [Module.Free O R] [Module.Finite O R]
  {n : ℕ} {d : Fin n → ℕ}

theorem block_lift (ψ : (E ⊗[O] R) ≃ₐ[E] Blocks d E)
    (j : (V ⊗[O] R) →ₐ[O] (E ⊗[O] R))
    (hj : ∀ (c : V) (r : R), j (c ⊗ₜ[O] r) = algebraMap V E c ⊗ₜ[O] r)
    (integral : ∀ y, ∃ B : Blocks d V,
      ∀ i, (B i).map (algebraMap V E) = ψ (j y) i) :
    ∃! F : (V ⊗[O] R) →ₐ[V] Blocks d V,
      ∀ y i, (F y i).map (algebraMap V E) = ψ (j y) i := by
  choose B hB using integral
  let u : Blocks d V →+* Blocks d E :=
    { toFun := fun A i => (algebraMap V E).mapMatrix (A i)
      map_zero' := funext fun i => map_zero ((algebraMap V E).mapMatrix
        : Matrix (Fin (d i)) (Fin (d i)) V →+* Matrix (Fin (d i)) (Fin (d i)) E)
      map_one' := funext fun i => map_one ((algebraMap V E).mapMatrix
        : Matrix (Fin (d i)) (Fin (d i)) V →+* Matrix (Fin (d i)) (Fin (d i)) E)
      map_add' := fun A C => funext fun i => map_add (algebraMap V E).mapMatrix (A i) (C i)
      map_mul' := fun A C => funext fun i => map_mul (algebraMap V E).mapMatrix (A i) (C i) }
  have inj : Function.Injective u := by
    intro A C eq
    funext i
    ext k l
    apply IsFractionRing.injective V E
    exact congrArg (fun D : Blocks d E => D i k l) eq
  have liftB (y) : u (B y) = ψ (j y) := funext (hB y)
  have scalar (c : V) : u (algebraMap V (Blocks d V) c) =
      algebraMap E (Blocks d E) (algebraMap V E c) := by
    have hv : algebraMap V (Blocks d V) c = c • (1 : Blocks d V) := by
      rw [Algebra.smul_def, mul_one]
    have he : algebraMap E (Blocks d E) (algebraMap V E c) =
        algebraMap V E c • (1 : Blocks d E) := by
      rw [Algebra.smul_def, mul_one]
    rw [hv, he]
    funext i
    ext k l
    change algebraMap V E (c * (1 : Matrix (Fin (d i)) (Fin (d i)) V) k l) =
      algebraMap V E c * (1 : Matrix (Fin (d i)) (Fin (d i)) E) k l
    by_cases h : k = l <;> simp [Matrix.one_apply, h]
  have jc (c : V) : j (algebraMap V (V ⊗[O] R) c) =
      algebraMap E (E ⊗[O] R) (algebraMap V E c) := by
    exact hj c 1
  let F : (V ⊗[O] R) →ₐ[V] Blocks d V :=
    { toFun := B
      map_zero' := inj (by rw [liftB, map_zero, map_zero, map_zero])
      map_one' := inj (by rw [liftB, map_one, map_one, map_one])
      map_add' := fun x y => inj (by rw [liftB, map_add, map_add, map_add, liftB, liftB])
      map_mul' := fun x y => inj (by rw [liftB, map_mul, map_mul, map_mul, liftB, liftB])
      commutes' := fun c => inj (by rw [liftB, jc, ψ.commutes, scalar]) }
  refine ⟨F, hB, ?_⟩
  intro G hG
  apply DFunLike.ext
  intro y
  apply inj
  exact (show u (G y) = ψ (j y) from funext (hG y)).trans (liftB y).symm

end Q473.BlockLift2276
