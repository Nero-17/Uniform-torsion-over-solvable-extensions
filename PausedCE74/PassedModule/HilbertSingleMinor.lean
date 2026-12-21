import Mathlib
namespace Q473Plus.Effect.Payload.HilbertSingle

theorem minor_map {K L R C : Type} [Field K] [Field L]
    (f : K →+* L) (A : Matrix R C K) {m : ℕ}
    (rows : Fin m → R) (cols : Fin m → C) :
    ((A.map f).submatrix rows cols).det = 0 ↔
      (A.submatrix rows cols).det = 0 := by
  change (f.mapMatrix (A.submatrix rows cols)).det = 0 ↔ _
  rw [← RingHom.map_det, map_eq_zero_iff f f.injective]

def minors {K R C : Type} [Field K] [Fintype C] (A : Matrix R C K) (h : ℕ) : Prop :=
  ∀ (rows : Fin (Fintype.card C - h + 1) ↪ R) (cols : Fin (Fintype.card C - h + 1) ↪ C),
    (A.submatrix rows cols).det = 0

theorem minors_map {K L R C : Type} [Field K] [Field L] [Fintype C]
    (f : K →+* L) (A : Matrix R C K) (h : ℕ) :
    minors (A.map f) h ↔ minors A h := by
  unfold minors
  exact forall_congr' fun rows => forall_congr' fun cols => minor_map f A rows cols

#print axioms minors_map
end Q473Plus.Effect.Payload.HilbertSingle

