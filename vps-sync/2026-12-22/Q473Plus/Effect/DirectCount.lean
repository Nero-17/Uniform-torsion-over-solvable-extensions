import Q473Plus.Effect.ChildRank
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]
  (root : Ranked K) (child : Ranked K → ∀ n : ℕ, ℕ → Option (Fin n) → Ranked K)
  (finiteCheck : Subtype (generated root child) → ℕ → Bool)
  (test : Subtype (generated root child) → ℕ → ℕ → ℕ → Bool)

abbrev Trial := ℕ ⊕ ℕ × ℕ × ℕ

def trial (i : ℕ) : Trial := (Encodable.decode i).getD (.inl 0)

theorem trial_code (z : Trial) : trial (Encodable.encode z) = z := by
  simp only [trial,Encodable.encodek,Option.getD_some]

def directRead (a : Subtype (generated root child)) (i : ℕ) : Candidate (Subtype (generated root child)) :=
  match trial i with
  | .inl d => .terminal d
  | .inr (n,u,_) => .projection n (descend root child a n u none)
      (fun j => descend root child a n u (some j))

def directVerify (a : Subtype (generated root child)) (i : ℕ) : Bool :=
  match trial i with
  | .inl d => decide (a.val.r = 0 ∨ a.val.d = 0) || finiteCheck a d
  | .inr (n,u,v) => test a n u v

theorem direct_count
    (finiteSound : ∀ a d, finiteCheck a d = true → ∀ b, a.val.family.valid b →
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d)
    (positiveSound : ∀ a n u v, test a n u v = true →
      (∀ j, Prod.Lex (· < ·) (· < ·) (child a.val n u j).rank a.val.rank) ∧
      geometricStep (generated root child) a (.projection n (descend root child a n u none)
        (fun j => descend root child a n u (some j))))
    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ d, finiteCheck a d = true) ∨ ∃ n u v, test a n u v = true)
    (a : Subtype (generated root child)) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    let P := generated root child
    let read := directRead root child
    let verify := directVerify root child finiteCheck test
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by
  intro P read verify
  have found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true := by
    intro x
    by_cases hz : x.val.r = 0 ∨ x.val.d = 0
    · refine ⟨Encodable.encode (Sum.inl 0 : Trial),?_⟩
      simp only [Candidate.accepts,read,verify,directVerify,directRead,trial_code,hz,
        decide_true,Bool.true_or,Candidate.decreases,Bool.and_self]
    rcases branches x (by omega) (by omega) with ⟨d,hd⟩ | ⟨n,u,v,h⟩
    · refine ⟨Encodable.encode (Sum.inl d : Trial),?_⟩
      simp only [Candidate.accepts,read,verify,directVerify,directRead,trial_code,hd,
        Bool.or_true,Candidate.decreases,Bool.and_self]
    · refine ⟨Encodable.encode (Sum.inr (n,u,v) : Trial),?_⟩
      have drop := (positiveSound x n u v h).1
      simp only [Candidate.accepts,read,verify,directVerify,directRead,trial_code,h,
        Bool.true_and,Candidate.decreases,Bool.and_eq_true_iff,decide_eq_true_eq]
      exact ⟨Candidate.drops_complete (measure P) (drop none),
        fun i => Candidate.drops_complete (measure P) (drop (some i))⟩
  refine ⟨found,verified_count P read verify found ?_ a hb⟩
  intro x i
  unfold read verify directRead directVerify
  cases trial i with
  | inl d =>
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    rintro (hz | hf)
    · exact hz.imp_right Or.inl
    · exact Or.inr (Or.inr (finiteSound x d hf))
  | inr p =>
    obtain ⟨n,u,v⟩ := p
    exact fun h => (positiveSound x n u v h).2
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
