import Mathlib

namespace Q473.Pullback2286
open Matrix

variable {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
    (V : Subring L) (P Q : Matrix ι ι L) (Z : Submodule V (ι → L))

def pulled (Q : Matrix ι ι L) (T : Set (ι → L)) : Set (ι → L) :=
  {z | Q *ᵥ z ∈ T}

theorem coordinates (inv : Q * P = 1)
    (cols : Z = Submodule.span V (Set.range (fun j => fun i => Q i j)))
    (z : ι → L) : Q *ᵥ z ∈ Z ↔ ∀ i, z i ∈ V := by
  have sumCol (c : ι → V) :
      (∑ j, c j • (fun i => Q i j)) = Q *ᵥ (fun j => (c j : L)) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    change (c j : L) * Q i j = Q i j * (c j : L)
    exact mul_comm _ _
  rw [cols]
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun V).mp hz
    rw [sumCol] at hc
    have rev : P * Q = 1 := mul_eq_one_comm.mp inv
    have he := congrArg (fun x : ι → L => P *ᵥ x) hc
    simp only [Matrix.mulVec_mulVec, rev, Matrix.one_mulVec] at he
    intro i
    rw [← he]
    exact (c i).property
  · intro hz
    exact (Submodule.mem_span_range_iff_exists_fun V).mpr
      ⟨fun i => ⟨z i, hz i⟩, sumCol (fun i => ⟨z i, hz i⟩)⟩

theorem normalize_inputs (inv : Q * P = 1)
    (cols : Z = Submodule.span V (Set.range (fun j => fun i => Q i j)))
    (T : Set (ι → L)) (δ p : L) (n b : ℕ) (M N : Matrix ι ι L)
    (lo : ∀ z ∈ Z, δ • z ∈ T) (hi : ∀ z ∈ T, z ∈ Z)
    (err : ∀ t ∈ T, ∃ u ∈ T, (M - N) *ᵥ t = p ^ (n - b) • u) :
    (∀ z : ι → L, (∀ i, z i ∈ V) → δ • z ∈ pulled Q T) ∧
    (∀ z ∈ pulled Q T, ∀ i, z i ∈ V) ∧
    (∀ z ∈ pulled Q T, ∃ y ∈ pulled Q T,
      (P * M * Q - P * N * Q) *ᵥ z = p ^ (n - b) • y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change Q *ᵥ (δ • z) ∈ T
    rw [Matrix.mulVec_smul]
    exact lo _ ((coordinates V P Q Z inv cols z).mpr hz)
  · intro z hz
    exact (coordinates V P Q Z inv cols z).mp (hi _ hz)
  · intro z hz
    obtain ⟨u, hu, he⟩ := err (Q *ᵥ z) hz
    refine ⟨P *ᵥ u, ?_, ?_⟩
    · change Q *ᵥ (P *ᵥ u) ∈ T
      rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
      exact hu
    · rw [← sub_mul, ← mul_sub, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]

end Q473.Pullback2286
