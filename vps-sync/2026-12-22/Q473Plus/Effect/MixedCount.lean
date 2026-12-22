import Q473Plus.Effect.RepresentedCount
import Q473Plus.Effect.TerminalTest
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    {Input Rep : Type} (interpret : Rep → Subtype P)

variable [Encodable Input] [Encodable Rep]
  (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)

  (finiteCheck : Subtype P → ℕ → Bool)

def mixedRead (a : Subtype P) (i : ℕ) : Candidate (Subtype P) :=
  match (Encodable.decode : ℕ → Option (ℕ ⊕ FinitePacket Input Rep)) i with
  | some (.inr v) => packetRead P interpret a v
  | some (.inl d) => .terminal d
  | none => .terminal 0

def mixedChecks (a : Subtype P) (i : ℕ) :=
  packetChecks P interpret checks a
    (((Encodable.decode : ℕ → Option (ℕ ⊕ FinitePacket Input Rep)) i).bind Sum.getRight?)

def mixedVerify (a : Subtype P) (i : ℕ) :=
  mixedTestStep P a (mixedChecks P interpret checks a i) (finiteCheck a)
    (mixedRead P interpret (Input := Input) a i)

theorem mixed_count
    (finiteSound : ∀ a d, finiteCheck a d = true → ∀ b, a.val.family.valid b →
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d)
    (represent : ∀ a : Subtype P, ∀ (i : ProjectionPacket P Input),
      i.2.2.1.val.family = a.val.family.powers.basePart (checks a (some i) i.1).V →
      (∀ j, (i.2.2.2 j).val.family = a.val.family.powers.fibrePart (checks a (some i) i.1).V j.val) →
      (∃ b, interpret b = i.2.2.1) ∧ ∀ j, ∃ f, interpret f = i.2.2.2 j)
    (witness : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d → (∃ d, finiteCheck a d = true) ∨
    ∃ (i : ProjectionPacket P Input) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m )
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) (mixedRead P interpret (Input := Input))
      (mixedVerify P interpret checks finiteCheck) x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) (mixedRead P interpret (Input := Input))
          (mixedVerify P interpret checks finiteCheck) found) a := by
  let read := mixedRead P interpret (Input := Input)
  let test := mixedVerify P interpret checks finiteCheck
  have found : ∀ x, ∃ i, Candidate.accepts (measure P) read test x i = true := by
    intro x
    have terminal (d : ℕ) (h : x.val.r = 0 ∨ x.val.d = 0 ∨ finiteCheck x d = true) :
        ∃ i, Candidate.accepts (measure P) read test x i = true := by
      let i := Encodable.encode (Sum.inl d : ℕ ⊕ FinitePacket Input Rep)
      have e : read x i = .terminal d := by simp only [i,read,mixedRead,Encodable.encodek]
      refine ⟨i,Bool.and_eq_true_iff.mpr ⟨?_,by rw [e]; rfl⟩⟩
      change mixedTestStep P x _ _ (read x i) = true
      rw [e]
      exact mixedTestStep_terminal P x _ _ d h
    by_cases hz : x.val.r = 0 ∨ x.val.d = 0
    · exact terminal 0 (hz.imp_right Or.inl)
    rcases witness x (by omega) (by omega) with ⟨d,hd⟩ | hw
    · exact terminal d (.inr (.inr hd))
    obtain ⟨v,n,b,f,eq,hb',hf,ha⟩ := represented_projection P interpret checks x (represent x) hw
    let i := Encodable.encode (Sum.inr v : ℕ ⊕ FinitePacket Input Rep)
    have e : read x i = .projection n b.val (fun j => (f j).val) := by
      simpa only [read,i,mixedRead,Encodable.encodek,packetRead] using eq
    refine ⟨i,Candidate.projection_accepts (measure P) read test x i n b f e ?_⟩
    change mixedTestStep P x (mixedChecks P interpret checks x i) (finiteCheck x) (read x i) = true
    rw [e]
    simp only [mixedChecks,i,Encodable.encodek]
    exact testStep_complete P x _ n b.val (fun j => (f j).val) hb' hf ha
  refine ⟨found,verified_count P read test found ?_ a hb⟩
  exact fun x i => mixedTestStep_sound P x _ _ (finiteSound x) _
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

