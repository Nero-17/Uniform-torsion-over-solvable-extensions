import Mathlib

namespace Q473.CE74.RightLattice1623
noncomputable section
variable {m n k : ℕ}
abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R

def equations (A : Fin k → Mat m m ℤ) (B : Fin k → Mat n n ℤ) :
    Mat m n ℤ →ₗ[ℤ] (Fin k → Mat m n ℤ) where
  toFun X i := A i * X - X * B i
  map_add' X Y := by
    funext i
    simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c X := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

variable (A : Fin k → Mat m m ℤ) (B : Fin k → Mat n n ℤ)

def kernelBasis := Module.Free.chooseBasis ℤ (LinearMap.ker (equations A B))

theorem kernel_iff (X : Mat m n ℤ) :
    X ∈ LinearMap.ker (equations A B) ↔ ∀ i, A i * X = X * B i := by
  rw [LinearMap.mem_ker, funext_iff]
  simp [equations, sub_eq_zero]

def rational (X : Mat m n ℤ) := X.map (algebraMap ℤ ℚ)

theorem clear (X : Mat m n ℚ)
    (h : ∀ i, rational (A i) * X = X * rational (B i)) :
    ∃ (d : ℤ) (Y : LinearMap.ker (equations A B)),
      d ≠ 0 ∧ rational Y.val = (d : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun p : Fin m × Fin n => X p.1 p.2)
  have ints (i : Fin m) (j : Fin n) :
      ∃ z : ℤ, algebraMap ℤ ℚ z = (b.val : ℚ) * X i j := by
    obtain ⟨z, hz⟩ := hb (i,j)
    exact ⟨z, by simpa only [zsmul_eq_mul] using hz⟩
  choose y hy using ints
  let Y : Mat m n ℤ := Matrix.of y
  have e : rational Y = (b.val : ℚ) • X := by
    ext i j
    exact hy i j
  have sub : Y ∈ LinearMap.ker (equations A B) := by
    apply (kernel_iff A B Y).2
    intro i
    have he : rational (A i * Y) = rational (Y * B i) := by
      unfold rational at *
      rw [Matrix.map_mul, Matrix.map_mul, e, Matrix.mul_smul, Matrix.smul_mul, h i]
    ext u v
    apply Int.cast_injective (α := ℚ)
    simpa [rational] using congrArg (fun W : Mat m n ℚ => W u v) he
  exact ⟨b.val, ⟨Y, sub⟩, mem_nonZeroDivisors_iff_ne_zero.mp b.property, e⟩

theorem end_semisimple (R M : Type*) [Ring R] [IsSemisimpleRing R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] :
    IsSemisimpleRing (Module.End Rᵐᵒᵖ M) :=
  IsSemisimpleRing.moduleEnd Rᵐᵒᵖ M

end
end Q473.CE74.RightLattice1623
