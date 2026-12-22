import SearchProgramCount
namespace Q473Plus.Effect.FiniteProof
open Machine Degree
variable {α I : Type} [DecidableEq α] [Fintype I]
    {K : Type} [Field K] [CharZero K]
    (root : I → ℕ → α) (D : ℕ) (result : List (α × ℕ))

def batchProgramBound : ℕ :=
  ∑ i, degreeMaximum D (fun e => value (root i e) result)

theorem batchProgramCount
    {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K))
    (samples : ∀ i e, 1 ≤ e → e ≤ D → ∀ m,
      (cutRanked (eqs i) e).family.occurs m → m ≤ value (root i e) result)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points (eqs i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ batchProgramBound root D result := by
  classical
  refine cut_degree_charts eqs D (fun i e => value (root i e) result) ?_ hd chart cover
  intro i e lo hi b hb
  let F := (cutRanked (eqs i) e).family
  have bd (s : Finset (F.points b)) : s.card ≤ value (root i e) result :=
    samples i e lo hi s.card (F.sample hb s Subtype.val Subtype.val_injective)
  have fin : Finite (F.points b) := by
    by_contra hf
    let : Infinite (F.points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (F.points b) (value (root i e) result + 1)
    exact (Nat.not_succ_le_self _) (hs ▸ bd s)
  let := Fintype.ofFinite (F.points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using bd Finset.univ⟩

#print axioms batchProgramCount
end Q473Plus.Effect.FiniteProof
