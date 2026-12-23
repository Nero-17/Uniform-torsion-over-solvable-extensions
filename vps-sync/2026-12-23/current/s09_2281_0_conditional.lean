import Mathlib
namespace Q473.CE74.S092281
open Matrix
/-- A is the inclusion of T in V, C represents multiplication by δ from V to T.
Strictly larger valuation is expressed by membership in δ times the maximal ideal. -/
theorem primitive_entry {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] (I : Ideal R) (proper : I ≠ ⊤)
    (δ : R) (hne : δ ≠ 0) (A C X Y : Matrix ι ι R)
    (hCA : C * A = δ • (1 : Matrix ι ι R)) (hX : X * A = A * Y)
    (u v : ι) (hu : IsUnit (Y u v)) :
    ∃ i j, ¬ ∃ z ∈ I, X i j = δ * z := by
  by_contra! h
  choose Z hZ he using h
  let B : Matrix ι ι R := Matrix.of Z
  have hB : X = δ • B := by
    ext i j
    exact he i j
  have eq : δ • (C * (B * A)) = δ • Y := by
    calc
      _ = C * ((δ • B) * A) := by rw [Matrix.smul_mul, Matrix.mul_smul]
      _ = C * (A * Y) := by rw [← hB, hX]
      _ = _ := by rw [← Matrix.mul_assoc, hCA, Matrix.smul_mul, Matrix.one_mul]
  have huv : (C * (B * A)) u v = Y u v := by
    apply mul_left_cancel₀ hne
    exact congrArg (fun M : Matrix ι ι R => M u v) eq
  have hy : Y u v ∈ I := by
    rw [← huv, Matrix.mul_apply]
    apply I.sum_mem
    intro j _
    apply I.mul_mem_left
    rw [Matrix.mul_apply]
    apply I.sum_mem
    intro k _
    exact I.mul_mem_right _ (hZ j k)
  obtain ⟨a, ha⟩ := hu
  rw [← ha] at hy
  have hone : (1 : R) ∈ I := by
    simpa using I.mul_mem_left (↑(a⁻¹) : R) hy
  apply proper
  apply top_unique
  intro r _
  simpa using I.mul_mem_left r hone
end Q473.CE74.S092281
