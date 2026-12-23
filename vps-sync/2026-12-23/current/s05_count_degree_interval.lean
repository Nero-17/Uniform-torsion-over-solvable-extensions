import Mathlib

namespace Q473.CountDegree

abbrev LevelGroup (m N : ℕ) := Matrix.GeneralLinearGroup (Fin (2 * m)) (ZMod N)

theorem totient_le (m N : ℕ) (hm : 0 < m) (hN : 0 < N) :
    N.totient ≤ Nat.card (LevelGroup m N) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  let f : ZMod N →+* Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod N) :=
    Matrix.scalar (Fin (2 * m))
  have inj : Function.Injective f.toMonoidHom := by
    intro a b hab
    change Matrix.scalar (Fin (2 * m)) a = Matrix.scalar (Fin (2 * m)) b at hab
    let i : Fin (2 * m) := ⟨0, by omega⟩
    simpa [Matrix.scalar_apply] using congrArg (fun A => A i i) hab
  have bound := Nat.card_le_card_of_injective (Units.map f.toMonoidHom)
    (Units.map_injective inj)
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  exact bound

noncomputable def degrees (m d N : ℕ) : Finset ℕ :=
  Finset.Icc 1 (d * Nat.card (LevelGroup m N) / N.totient)

theorem mem_degrees {m d N r : ℕ} (hN : 0 < N) :
    r ∈ degrees m d N ↔ 0 < r ∧ N.totient * r ≤ d * Nat.card (LevelGroup m N) := by
  simp only [degrees, Finset.mem_Icc, Nat.le_div_iff_mul_le (Nat.totient_pos.mpr hN),
    Nat.mul_comm r N.totient, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

theorem nonempty {m d N : ℕ} (hm : 0 < m) (hd : 0 < d) (hN : 0 < N) :
    (degrees m d N).Nonempty := by
  refine ⟨1, (mem_degrees hN).mpr ⟨Nat.one_pos, ?_⟩⟩
  rw [Nat.mul_one]
  exact (totient_le m N hm hN).trans (Nat.le_mul_of_pos_left _ hd)

end Q473.CountDegree

