import Q473Hilbert1113

namespace Q473Plus.Effect.Payload
open Atlas

variable {K : Type} [Encodable K] {n : ℕ}

def enumeratePresentation1113 (fallback : PresentationCode K n) (i : ℕ) :
    PresentationCode K n :=
  (Encodable.decode (α := PresentationCode K n) i).getD fallback

theorem enumeratePresentation1113_right (fallback D : PresentationCode K n) :
    enumeratePresentation1113 fallback (Encodable.encode D) = D := by
  simp [enumeratePresentation1113]

theorem boundedPresentation1113 (fallback D : PresentationCode K n)
    (solve : Query K Empty → Bool) (one : K) (valid : Query K (Fin n))
    (orbit : Query K (Fin n ⊕ Fin n)) (ok : Query.checkOrbit solve one valid orbit D = true) :
    ∃ i ≤ Encodable.encode D,
      scanOrbit1113 solve one valid orbit (enumeratePresentation1113 fallback)
        (Encodable.encode D + 1) = some i ∧
      Query.checkOrbit solve one valid orbit (enumeratePresentation1113 fallback i) = true ∧
      ∀ j < i, Query.checkOrbit solve one valid orbit (enumeratePresentation1113 fallback j) ≠ true := by
  have h := scanOrbit1113_spec solve one valid orbit (enumeratePresentation1113 fallback)
    (Encodable.encode D + 1)
  cases e : scanOrbit1113 solve one valid orbit (enumeratePresentation1113 fallback)
      (Encodable.encode D + 1) with
  | none =>
    rw [e] at h
    exfalso
    apply h (Encodable.encode D) (Nat.lt_succ_self _)
    rwa [enumeratePresentation1113_right]
  | some i =>
    rw [e] at h
    exact ⟨i, Nat.le_of_lt_succ h.1, rfl, h.2⟩

end Q473Plus.Effect.Payload
