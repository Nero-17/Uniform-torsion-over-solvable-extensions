import SearchPath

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
    (hit : ∀ x, (∃ d, leaf x d = true) ∨ ∃ n i v, gate x n i v = true)

include good small cut in
theorem path_safe (x : BranchPath) (u : Instruction BranchPath) (t : ℕ)
    (ok : pathVerify leaf gate x u t = true) (m : ℕ) (hm : postOccurs (pathFamily root A) x m) :
    sampleCheck (postOccurs (pathFamily root A)) m u := by
  unfold pathVerify at ok
  cases e : Encodable.decode (α := ℕ ⊕ ℕ × ℕ × ℕ) t with
  | none =>
    rw [e] at ok
    exact Bool.false_ne_true ok |>.elim
  | some arg =>
    cases arg with
    | inl d =>
      rw [e] at ok
      obtain ⟨hd,eq⟩ := Bool.and_eq_true_iff.mp ok
      have eu : u = .leaf d := Encodable.encode_injective (of_decide_eq_true eq)
      subst u
      obtain ⟨b,hb,⟨emb⟩⟩ := hm
      obtain ⟨fin,le⟩ := small x d hd b hb
      exact (by simpa using Nat.card_le_card_of_injective emb emb.injective :
        m ≤ Nat.card ((pathFamily root A x).family.points b)).trans le
    | inr q =>
      obtain ⟨n,i,v⟩ := q
      rw [e] at ok
      obtain ⟨hg,eq⟩ := Bool.and_eq_true_iff.mp ok
      have eu : u = projectLabels (descendPath x n i) :=
        Encodable.encode_injective (of_decide_eq_true eq)
      subst u
      obtain ⟨valid,avoid⟩ := cut x n i v hg
      let s := atlasStage A (pathFamily root A x) n i
      have h : s.Valid := atlasStage_sound A _ _ _ valid
      have rule := s.actual_rule h (path_good root A good x) (s.finite_rule h avoid).2
      exact project_safe (pathFamily root A) x s h (descendPath x n i)
        (path_labels root A x n i valid) rule.2 m hm

include cut hit in
theorem path_step (x : BranchPath) (hx : (pathFamily root A x).family.FibreAt ℂ) :
    Progress (pathVerify leaf gate) (pathFamily root A) x := by
  apply path_progress root A leaf gate x hx
  rcases hit x with h | ⟨n,i,v,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨n,i,v,h,(cut x n i v h).1⟩

include good cut hit in
theorem path_halts : CanPost (parseCode (pathVerify leaf gate)) [] :=
  all_halt _ (pathFamily root A) (path_step root A leaf gate cut hit) [] good

include good small cut hit in
theorem path_result : Degree.familyBound root.family
    (postBound (parseCode (pathVerify leaf gate)) []
      (path_halts root A leaf gate good cut hit)) :=
  post_result _ (pathFamily root A) (path_safe root A leaf gate good small cut) [] _

#print axioms path_halts
#print axioms path_result
end Q473Plus.Effect.FiniteProof
