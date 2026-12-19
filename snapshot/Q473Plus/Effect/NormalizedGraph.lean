import Q473Plus.Effect.NormalizeTest
import Q473Plus.Effect.EncodedGraphIso
import Q473Plus.Effect.TranslationTest
namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.RankTables MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def normalized (u : Fin r → Ω) : Prop := ∃ h : u ≠ 0, u = normalizeProjective u h

def normQuery (one : R) (a : Fin r → I) : Query R I :=
  .atom (normalizeTest one (fun i => .var (a i)) a)

theorem normQuery_spec (c : R → k) (one : R) (a : Fin r → I) (x : I → Ω) :
    holds c (normQuery one a) x ↔ normalized (x ∘ a) := by
  have h : (fun i => aeval x ((Formula.var (R := R) (a i)).poly c)) = x ∘ a := by
    funext i
    simp [Formula.poly]
  rw [normQuery,holds,normalizeTest_spec,h]
  rfl

def pairTarget (one : R) (q : Query R (Fin r)) : Query R (Fin (r+r)) :=
  .both (.both (normQuery one (Fin.castAdd r)) (rename (Fin.castAdd r) q))
    (.both (normQuery one (Fin.natAdd r)) (rename (Fin.natAdd r) q))

def graphOutput (one : R) (q : Query R (Fin 3 × Fin r)) : Query R (Fin r ⊕ Fin (r+r)) :=
  .both (normQuery one Sum.inl) (rename (fun j => if j.1 = 0 then Sum.inr (Fin.castAdd r j.2)
    else if j.1 = 1 then Sum.inr (Fin.natAdd r j.2) else Sum.inl j.2) q)

theorem pairTarget_spec (c : R → k) (one : R) (q : Query R (Fin r)) (x : Fin (r+r) → Ω) :
    holds c (pairTarget one q) x ↔
      (normalized (x ∘ Fin.castAdd r) ∧ holds c q (x ∘ Fin.castAdd r)) ∧
      (normalized (x ∘ Fin.natAdd r) ∧ holds c q (x ∘ Fin.natAdd r)) := by
  rw [pairTarget,holds,holds,holds,normQuery_spec,normQuery_spec,holds_rename,holds_rename]

theorem graphOutput_spec (c : R → k) (one : R) (q : Query R (Fin 3 × Fin r))
    (x : Fin (r+r) → Ω) (u : Fin r → Ω) :
    holds c (graphOutput one q) (Sum.elim u x) ↔
      normalized u ∧ holds c q (triple (x ∘ Fin.castAdd r) (x ∘ Fin.natAdd r) u) := by
  rw [graphOutput,holds,normQuery_spec,holds_rename]
  apply and_congr Iff.rfl
  apply iff_of_eq
  apply congrArg (holds c q)
  funext j
  rcases j with ⟨i,l⟩
  fin_cases i <;> rfl
end Q473Plus.Effect.Atlas.Query
