import Q473Plus.Lie.CommonDenom

namespace Q473Plus.Effect
open Polynomial

private theorem scalarClear22 (R : Type*) {F ι : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype ι] (w : ι → F) :
    ∃ d : R, d ≠ 0 ∧ ∃ v : ι → R, ∀ i, algebraMap R F (v i) = w i * algebraMap R F d := by
  obtain ⟨d, hd, v, hv⟩ := Q473Plus.Lie.Greenberg.simultaneous R (fun i => C (w i))
  refine ⟨d, hd, fun i => (v i).coeff 0, fun i => ?_⟩
  rw [← coeff_map, hv, ← map_mul, coeff_C_zero, mul_comm]

theorem clearAtlasSection22 (R : Type*) {F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] {r m : ℕ}
    (T : Fin r → Matrix (Fin m) (Fin m) F) (P Q H : Fin r → F) :
    ∃ d : R, d ≠ 0 ∧ ∃ A : Fin r → Matrix (Fin m) (Fin m) R,
    ∃ p q h e : Fin r → R,
    (∀ j a b, algebraMap R F (A j a b) = T j a b * algebraMap R F d) ∧
    (∀ j, algebraMap R F (p j) = P j * algebraMap R F d) ∧
    (∀ j, algebraMap R F (q j) = Q j * algebraMap R F d) ∧
    (∀ j, algebraMap R F (h j) = H j * algebraMap R F d) ∧
    (∀ j, algebraMap R F (e j) = (T j).det * algebraMap R F d) := by
  let w : (Fin r × Fin m × Fin m) ⊕ (Fin r ⊕ (Fin r ⊕ (Fin r ⊕ Fin r))) → F :=
    Sum.elim (fun x => T x.1 x.2.1 x.2.2)
      (Sum.elim P (Sum.elim Q (Sum.elim H (fun j => (T j).det))))
  obtain ⟨d, hd, v, hv⟩ := scalarClear22 R w
  exact ⟨d, hd, fun j => Matrix.of fun a b => v (.inl (j,a,b)),
    fun j => v (.inr (.inl j)), fun j => v (.inr (.inr (.inl j))),
    fun j => v (.inr (.inr (.inr (.inl j)))), fun j => v (.inr (.inr (.inr (.inr j)))),
    fun j a b => hv (.inl (j,a,b)), fun j => hv (.inr (.inl j)),
    fun j => hv (.inr (.inr (.inl j))), fun j => hv (.inr (.inr (.inr (.inl j)))),
    fun j => hv (.inr (.inr (.inr (.inr j))))⟩

end Q473Plus.Effect
