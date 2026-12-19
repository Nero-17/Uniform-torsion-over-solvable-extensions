import Q473.PolarBridge.BettiComparison

noncomputable section
namespace Q473.PolarBridge.BettiComparison

variable {S : Type} [Ring S] [StarRing S] {N : ℕ} (D : BettiComparison S N)

def integralEntry (x : S) (i j : Fin N) : ℤ := (D.lattice x i j).choose

def integralMatrices : S →+* Matrix (Fin N) (Fin N) ℤ := by
  letI := D.ring
  let includeQ : Matrix (Fin N) (Fin N) ℤ →+* Matrix (Fin N) (Fin N) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have inj : Function.Injective includeQ := by
    intro x y h
    apply Matrix.ext
    intro i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun m => m i j) h)
  let A (x : S) : Matrix (Fin N) (Fin N) ℤ := Matrix.of (D.integralEntry x)
  have he (x : S) : includeQ (A x) = D.rat (D.f x) := by
    apply Matrix.ext
    intro i j
    exact (D.lattice x i j).choose_spec.symm
  exact {
    toFun := A
    map_zero' := inj (by rw [he, map_zero, map_zero, map_zero])
    map_one' := inj (by rw [he, map_one, map_one, map_one])
    map_add' := fun x y => inj (by rw [he, map_add, map_add, map_add, he, he])
    map_mul' := fun x y => inj (by rw [he, map_mul, map_mul, map_mul, he, he]) }

theorem integralMatrices_injective : Function.Injective D.integralMatrices := by
  intro x y h
  apply D.hinj
  apply D.faithful
  apply Matrix.ext
  intro i j
  have he (r : S) : D.rat (D.f r) i j = (D.integralMatrices r i j : ℚ) :=
    (D.lattice r i j).choose_spec
  rw [he, he, h]

def integralAction : S →+* Module.End ℤ (Fin N → ℤ) where
  toFun x := Matrix.toLin' (D.integralMatrices x)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_add' x y := by rw [map_add, map_add]
  map_mul' x y := by rw [map_mul, Matrix.toLin'_mul]; rfl

theorem integralAction_injective : Function.Injective D.integralAction :=
  Matrix.toLin'.injective.comp D.integralMatrices_injective

end Q473.PolarBridge.BettiComparison
end
