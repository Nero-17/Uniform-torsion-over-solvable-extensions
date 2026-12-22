import SearchPathEnd
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (leaf : BranchPath → ℕ → Bool) (gate : BranchPath → ℕ → ℕ → ℕ → Bool)
    (good : root.family.FibreAt ℂ)
    (small : ∀ x d, leaf x d = true → Degree.familyBound (pathFamily root A x).family d)
    (cut : ∀ x n i v, gate x n i v = true →
      let a := pathFamily root A x
      atlasTest A a n i = true ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (atlasStage A a n i).V n)
    (live : BranchPath → Prop)
    (hit : ∀ x, live x → (∃ d, leaf x d = true) ∨
      ∃ n i v, gate x n i v = true ∧ ∀ b, live (descendPath x n i b))

include cut hit in
theorem reachable_halts (x : BranchPath) (hx : live x) :
    CanPost (parseCode (pathVerify leaf gate)) x := by
  rcases hit x hx with ⟨d,hd⟩ | ⟨n,i,v,hg,hl⟩
  · apply post_emit _ x (.leaf d) (Encodable.encode (Sum.inl d : ℕ ⊕ ℕ × ℕ × ℕ))
    · unfold pathVerify
      rw [Encodable.encodek]
      simp [hd]
    · simp [plans,Machine.support]
  · apply post_emit _ x (projectLabels (descendPath x n i))
      (Encodable.encode (Sum.inr (n,i,v) : ℕ ⊕ ℕ × ℕ × ℕ))
    · unfold pathVerify
      rw [Encodable.encodek]
      simp [hg]
    · intro y hy
      obtain ⟨b,rfl⟩ := project_child _ _ hy
      have lt : Prod.Lex (· < ·) (· < ·)
          (pathFamily root A (descendPath x n i b)).rank (pathFamily root A x).rank :=
        (rebuilt_spec A _ n i (cut x n i v hg).1).1 b
      exact reachable_halts _ (hl b)
termination_by (pathFamily root A x).rank
decreasing_by exact lt

include good small cut hit in
theorem reachable_result (start : live []) : Degree.familyBound root.family
    (postBound (parseCode (pathVerify leaf gate)) []
      (reachable_halts root A leaf gate cut live hit [] start)) :=
  post_result _ (pathFamily root A) (path_safe root A leaf gate good small cut) [] _

#print axioms reachable_halts
#print axioms reachable_result
end Q473Plus.Effect.FiniteProof
