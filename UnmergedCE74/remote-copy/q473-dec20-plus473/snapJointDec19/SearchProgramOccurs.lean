import SearchProgramCount
namespace Q473Plus.Effect.FiniteProof
open Machine Degree Payload.GeometricFamily
variable {α : Type} [DecidableEq α] [Encodable α]
    {K : Type} [Field K]

theorem searchOccursBound (a : Ranked K) (x : α)
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (same : ∀ m, a.family.occurs m → occ x m)
    (safe : ∀ y u t, verify y u t = true → ∀ k, occ y k → sampleCheck occ k u)
    (halt : CanPost (parseCode verify) x) :
    Degree.familyBound a.family (postBound (parseCode verify) x halt) := by
  classical
  let ticket := postTicket (parseCode verify) x halt
  have ok := post_sound (parseCode verify) occ
    (parse_local verify _ safe) ticket.val [] (by simp)
    (x,postBound (parseCode verify) x halt) (value_mem x _ ticket.property)
  intro b hb
  have bd (s : Finset (a.family.points b)) :
      s.card ≤ postBound (parseCode verify) x halt :=
    ok _ (same _ (a.family.sample hb s Subtype.val Subtype.val_injective))
  have fin : Finite (a.family.points b) := by
    by_contra hf
    let : Infinite (a.family.points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (a.family.points b)
      (postBound (parseCode verify) x halt + 1)
    exact (Nat.not_succ_le_self _) (hs ▸ bd s)
  let := Fintype.ofFinite (a.family.points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using bd Finset.univ⟩

theorem searchOccursCount {I : Type} [Fintype I] [CharZero K]
    (root : I → ℕ → α)
    (verify : I → ℕ → α → Instruction α → ℕ → Bool)
    (D : ℕ)
    (halt : ∀ i e, 1 ≤ e → e ≤ D → CanPost (parseCode (verify i e)) (root i e))
    {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K))
    (occ : I → ℕ → α → ℕ → Prop)
    (same : ∀ i e, 1 ≤ e → e ≤ D → ∀ m,
      (cutRanked (eqs i) e).family.occurs m → occ i e (root i e) m)
    (safe : ∀ i e, 1 ≤ e → e ≤ D → ∀ x u t, verify i e x u t = true →
      ∀ k, occ i e x k → sampleCheck (occ i e) k u)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points (eqs i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ searchProgramBound root (fun i e => parseCode (verify i e)) D halt := by
  refine searchProgramCount root (fun i e => parseCode (verify i e)) D halt eqs ?_ hd chart cover
  intro i e lo hi
  exact searchOccursBound _ (root i e) (verify i e) (occ i e)
    (same i e lo hi) (safe i e lo hi) (halt i e lo hi)

#print axioms searchOccursCount
end Q473Plus.Effect.FiniteProof
