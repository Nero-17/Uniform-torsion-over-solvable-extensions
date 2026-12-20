import CommonLayerPrepare
import SearchRootBatchCount
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {K I α : Type} [Field K] [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ)
    (inner : α → ℕ → Prop) [DecidableEq α] [Encodable α]
    (entry : ℕ → Option α) (test : α → Instruction (ℕ ⊕ α) → ℕ → Bool)

def rootCheck : ℕ ⊕ α → Instruction (ℕ ⊕ α) → ℕ → Bool
  | .inl n, .extend (.inr b), _ => decide (entry n = some b)
  | .inl _, _, _ => false
  | .inr a, u, t => test a u t

theorem rootSafe
    (eqn : ∀ n b, entry n = some b → ∀ m, nativeRootOccurs E D inner (.inl n) m → inner b m)
    (sound : ∀ a u t, test a u t = true → ∀ m, inner a m →
      sampleCheck (nativeRootOccurs E D inner) m u)
    (x : ℕ ⊕ α) (u : Instruction (ℕ ⊕ α)) (t : ℕ) (ok : rootCheck entry test x u t = true)
    (m : ℕ) (hm : nativeRootOccurs E D inner x m) :
    sampleCheck (nativeRootOccurs E D inner) m u := by
  cases x with
  | inr a => exact sound a u t ok m hm
  | inl n =>
    cases u with
    | extend y =>
      cases y with
      | inl j => simp [rootCheck] at ok
      | inr b =>
        simp only [rootCheck,decide_eq_true_eq] at ok
        exact eqn n b ok m hm
    | _ => simp [rootCheck] at ok

def entryGood (good : α → Prop) : ℕ ⊕ α → Prop
  | .inl n => ∃ b, entry n = some b ∧ good b
  | .inr b => good b

def entryRank (rank : α → ℕ × ℕ) : ℕ ⊕ α → ℕ × ℕ
  | .inl n => ((entry n).map rank).getD (0,0)
  | .inr b => rank b

theorem entryStep (good : α → Prop) (rank : α → ℕ × ℕ)
    (step : ∀ b, good b → Preparation (rootCheck entry test) (entryGood entry good)
      (entryRank entry rank) (rank b) (.inr b)) :
    ∀ x, entryGood entry good x → Preparation (rootCheck entry test) (entryGood entry good)
      (entryRank entry rank) (entryRank entry rank x) x := by
  rintro (n|b) h
  · obtain ⟨b,hb,hg⟩ := h
    simp only [entryRank,hb,Option.map_some,Option.getD_some]
    exact Preparation.extend (t := 0) (by simp [rootCheck,hb]) (step b hg)
  · exact step b h
#print axioms rootSafe
#print axioms entryStep
end Q473Plus.Effect.FiniteProof