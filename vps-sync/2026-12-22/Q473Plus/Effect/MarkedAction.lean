import Q473Plus.Effect.ProjectiveTest
namespace Q473Plus.Effect.Atlas
open Q473Plus.Effect.RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p m : ℕ}

def markedAction (one : R) (r : ℕ) (slots : Fin m → Fin r → Fin p) :
    Test R ((Fin r × Fin r) ⊕ Fin p ⊕ Fin p) :=
  matrixAll one fun t => projectiveTest one (fun i j => Sum.inl (i,j))
    (fun i => Sum.inr (Sum.inl (slots t i))) (fun i => Sum.inr (Sum.inr (slots t i)))

theorem markedAction_spec (c : R → k) (one : R) (slots : Fin m → Fin r → Fin p)
    (M : Matrix (Fin r) (Fin r) Ω) (x y : Fin p → Ω) :
    (markedAction one r slots).holds c (Sum.elim (fun ij => M ij.1 ij.2) (Sum.elim x y)) ↔
      ∀ t, ∃ h : M.mulVec (x ∘ slots t) ≠ 0,
        y ∘ slots t = normalizeProjective (M.mulVec (x ∘ slots t)) h := by
  rw [markedAction,matrixAll_spec]
  apply forall_congr'
  intro t
  rw [projectiveTest_spec]
  rfl

theorem markedOrbit_spec (c : R → k) (one : R) (hone : c one = 1)
    (slots : Fin m → Fin r → Fin p)
    (q : Query R ((Fin r × Fin r) ⊕ Fin p ⊕ Fin p)) (x y : Fin p → Ω) :
    Query.holds c (Query.unitExists one r (.both q (.atom (markedAction one r slots))))
      (Sum.elim x y) ↔
    ∃ M : (Matrix (Fin r) (Fin r) Ω)ˣ,
      Query.holds c q (Sum.elim (fun ij => M.val ij.1 ij.2) (Sum.elim x y)) ∧
      ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
        y ∘ slots t = normalizeProjective (M.val.mulVec (x ∘ slots t)) h := by
  rw [Query.unitExists_spec c one hone]
  apply exists_congr
  intro M
  rw [Query.holds,Query.holds,markedAction_spec]
end Q473Plus.Effect.Atlas
