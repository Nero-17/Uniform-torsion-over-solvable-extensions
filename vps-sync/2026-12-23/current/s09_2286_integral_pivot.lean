import Mathlib

namespace Q473Plus.Lie.Nearby
open Matrix

theorem integral_pivot473 {V F K I J : Type*} [CommRing V] [IsDomain V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Field K]
    [Fintype I] [Fintype J] (A : Matrix I J V)
    (P : Matrix I I F) (Q : Matrix J J F) (w : I → F) (u : J → F)
    (c : F) (_hc : c ≠ 0)
    (h : A.map (algebraMap V F) = c⁻¹ • (P * vecMulVec w u * Q))
    (i : I) (j : J) (hp : IsUnit (A i j)) (φ : V →+* K) :
    ∃ (x : I → V) (y : J → V), A = vecMulVec x y ∧
      A.map φ = vecMulVec (φ ∘ x) (φ ∘ y) ∧ φ (A i j) ≠ 0 ∧ A.map φ ≠ 0 := by
  rw [mul_vecMulVec, vecMulVec_mul] at h
  have entry (a : I) (b : J) :
      algebraMap V F (A a b) = c⁻¹ * ((P *ᵥ w) a * (u ᵥ* Q) b) := by
    exact congrArg (fun M : Matrix I J F => M a b) h
  have minor (a : I) (b : J) : A a b * A i j = A a j * A i b := by
    apply IsFractionRing.injective V F
    rw [map_mul, map_mul, entry, entry, entry, entry]
    ring
  obtain ⟨t, ht⟩ := hp.exists_right_inv
  let x := fun a => A a j
  let y := fun b => A i b * t
  have fac : A = vecMulVec x y := by
    ext a b
    change A a b = A a j * (A i b * t)
    rw [← mul_assoc, ← minor, mul_assoc, ht, mul_one]
  have nz := (hp.map φ).ne_zero
  refine ⟨x, y, fac, ?_, nz, ?_⟩
  · ext a b
    rw [fac]
    exact map_mul φ (x a) (y b)
  · intro z
    exact nz (congrArg (fun M : Matrix I J K => M i j) z)

end Q473Plus.Lie.Nearby

