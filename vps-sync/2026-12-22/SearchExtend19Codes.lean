import SearchExtend19Tagged

namespace Q473Plus.Effect.FiniteProof.Extend19

def compareCodes (extend : ℕ → ℕ) (e n e' n' : List ℕ) : Bool :=
  decide (e' = e.map extend ∧ n' = n.map extend)

variable {P Q : Type} (src : ℕ → P) (dst : ℕ → Q)
    (map : P → Q) (extend : ℕ → ℕ)

theorem decodeMap (compat : ∀ i, dst (extend i) = map (src i))
    (xs : List ℕ) :
    (xs.map extend).map dst = (xs.map src).map map := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, compat, ih]

theorem compareExact (compat : ∀ i, dst (extend i) = map (src i))
    (faithful : Function.Injective dst) (e n e' n' : List ℕ) :
    compareCodes extend e n e' n' = true ↔
      e'.map dst = (e.map src).map map ∧ n'.map dst = (n.map src).map map := by
  rw [← decodeMap src dst map extend compat e, ← decodeMap src dst map extend compat n]
  unfold compareCodes
  rw [decide_eq_true_iff]
  have inj : Function.Injective (List.map dst) := by
    intro x y h
    induction x generalizing y with
    | nil => cases y <;> simp_all
    | cons z zs ih =>
      cases y with
      | nil => simp at h
      | cons w ws =>
        simp only [List.map_cons,List.cons.injEq] at h
        rw [faithful h.1, ih h.2]
  exact and_congr inj.eq_iff.symm inj.eq_iff.symm

#print axioms compareExact
end Q473Plus.Effect.FiniteProof.Extend19
