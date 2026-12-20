import MetricWeilLevel
import Q473Plus.Effect.EffectivePrime

namespace Q473Plus.Effect.RankTables
open Module Matrix

theorem metric_disc_transfer {R L : Type} [Ring R] [Ring L]
    (e : R ≃+* L) {m n k D : ℕ} (b : Basis (Fin k) ℤ R)
    (f : R →+* Matrix (Fin n) (Fin n) ℤ)
    {P : Prop} (a : P → R → Matrix (Fin m) (Fin m) ℤ)
    (tr : ∀ p x, (a p x).trace = (f x).trace)
    (bound : ∀ c : Basis (Fin (finrank ℤ L)) ℤ L, ∃ p : P,
      (Matrix.of fun j l => (a p (e.symm (c j * c l))).trace).det.natAbs ≤ D) :
    (Matrix.of fun j l => (f (b j) * f (b l)).trace).det.natAbs ≤ D := by
  have hk : finrank ℤ L = k := by
    simpa using finrank_eq_card_basis (b.map e.toAddEquiv.toIntLinearEquiv)
  rw [hk] at bound
  obtain ⟨p,h⟩ := bound (b.map e.toAddEquiv.toIntLinearEquiv)
  have he (j : Fin k) : (b.map e.toAddEquiv.toIntLinearEquiv) j = e (b j) := by
    rw [Basis.map_apply]
    rfl
  simpa only [he, map_mul, RingEquiv.symm_apply_apply, tr] using h

#print axioms metric_disc_transfer
end Q473Plus.Effect.RankTables
