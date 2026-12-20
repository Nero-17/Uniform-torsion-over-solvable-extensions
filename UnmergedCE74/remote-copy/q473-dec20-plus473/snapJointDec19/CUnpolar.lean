import MetricDiscSameLattice

namespace Q473Plus.Effect.RankTables
open Module Matrix
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Division Q473.GroupTheory Q473.Rank Q473Plus.Lie.Primes CornerTransport

theorem unpolar_corner_det {n m k r : ℕ}
    (i : Matrix (Fin m) (Fin n) ℤ) (p : Matrix (Fin n) (Fin m) ℤ)
    (split : p * i = 1) (a : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (z : Fin r → Matrix (Fin m) (Fin m) ℤ)
    (ker : ∀ j, p * z j * i = 0) :
    let x := Sum.elim (fun j => i * a j * p) z
    (Matrix.of fun j l => (a j * a l).trace).det ∣
      (Matrix.of fun j l => (x j * x l).trace).det := by
  intro x
  have corner (b : Matrix (Fin n) (Fin n) ℤ) (y : Matrix (Fin m) (Fin m) ℤ) :
      (i * b * p * y).trace = (b * (p * y * i)).trace := by
    rw [Matrix.mul_assoc i b p, Matrix.mul_assoc i (b * p) y, Matrix.trace_mul_comm i]
    simp only [Matrix.mul_assoc]
  have h : (Matrix.of fun j l => (x j * x l).trace) =
      Matrix.fromBlocks (Matrix.of fun j l => (a j * a l).trace) 0 0
        (Matrix.of fun j l => (z j * z l).trace) := by
    ext j l
    cases j with
    | inl j =>
      cases l with
      | inl l =>
        change (i * a j * p * (i * a l * p)).trace = (a j * a l).trace
        rw [corner, ← Matrix.mul_assoc p (i * a l) p, ← Matrix.mul_assoc p i (a l),
          split, one_mul, Matrix.mul_assoc (a l) p i, split, mul_one]
      | inr l =>
        change (i * a j * p * z l).trace = 0
        rw [corner, ker, mul_zero, Matrix.trace_zero]
    | inr j =>
      cases l with
      | inl l =>
        change (z j * (i * a l * p)).trace = 0
        rw [Matrix.trace_mul_comm, corner, ker, mul_zero, Matrix.trace_zero]
      | inr l => rfl
  rw [h, Matrix.det_fromBlocks_zero₂₁]
  exact dvd_mul_right _ _

theorem unpolar_same_lattice {R S V : Type} [Ring R] [Ring S] [AddCommGroup V]
    [Module R V] {L : Subring R} (e : S ≃+* ↥L) (Λ : AddSubgroup V)
    {n m k r D : ℕ} (basis : Λ ≃ₗ[ℤ] (Fin n → ℤ)) (b : Basis (Fin k) ℤ S)
    (i : Matrix (Fin m) (Fin n) ℤ) (p : Matrix (Fin n) (Fin m) ℤ)
    (split : p * i = 1) (z : Fin r → Matrix (Fin m) (Fin m) ℤ)
    (ker : ∀ j, p * z j * i = 0)
    (ambient : ∀ c : Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L,
      ∃ pres : ∀ u : L, ∀ v ∈ Λ, u.val • v ∈ Λ,
      let x := Sum.elim (fun j => i * matrixAction (integralAction e Λ pres) basis
        (e.symm (c j)) * p) z
      (Matrix.of fun j l => (x j * x l).trace).det.natAbs ∈ Set.Ioc 0 D) :
    ∃ pres : ∀ u : L, ∀ v ∈ Λ, u.val • v ∈ Λ,
      (Matrix.of fun j l => (matrixAction (integralAction e Λ pres) basis (b j) *
        matrixAction (integralAction e Λ pres) basis (b l)).trace).det.natAbs ≤ D := by
  apply metric_disc_same_lattice e Λ basis b
  intro c
  obtain ⟨pres, h⟩ := ambient c
  refine ⟨pres, ?_⟩
  let f := matrixActionRing (integralAction e Λ pres) basis
  change (Matrix.of fun j l => (f (e.symm (c j * c l))).trace).det.natAbs ≤ D
  simp only [map_mul]
  exact le_trans (Nat.le_of_dvd h.1 (Int.natAbs_dvd_natAbs.mpr
    (unpolar_corner_det i p split (fun j => f (e.symm (c j))) z ker))) h.2

end Q473Plus.Effect.RankTables
