import Q473Plus.Effect.CheckedRank
import Q473Plus.Effect.RankDomain
import Q473Plus.Effect.RankZero
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

def geometricStep (a : Subtype P) : Candidate (Subtype P) → Prop
  | .terminal d => a.val.r = 0 ∨ a.val.d = 0 ∨
      ∀ b, a.val.family.valid b → Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d
  | .projection n b f =>
      ∃ V : ∀ i, Set ↥(a.val.family.powers.W i),
        b.val.family = a.val.family.powers.basePart V ∧
        (∀ i : Fin n, (f i).val.family = a.val.family.powers.fibrePart V i.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
          z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ V n

theorem geometric_compile (a : Subtype P) (s : Candidate (Subtype P))
    (geom : geometricStep P a s) (h : Candidate.decreases (measure P) a s = true)
    (k : ℕ) (occ : a.val.family.occurs k) :
    Represents (fun c : Smaller (measure P) a => c.val.val.family.occurs)
      (Candidate.compile (measure P) a s h) k := by
  cases s with
  | terminal d =>
    apply Represents.finite
    by_cases hz : a.val.r = 0 ∨ a.val.d = 0
    · cases empty_split a.val hz k occ with
      | finite le => exact le.trans (Nat.zero_le _)
    simp only [geometricStep] at geom
    obtain ⟨b,hb,⟨e⟩⟩ := occ
    have hb' := (geom.resolve_left (fun hr => hz (.inl hr))).resolve_left (fun hd => hz (.inr hd)) b hb
    letI := hb'.1
    exact (by simpa using Nat.card_le_card_of_injective e e.injective : k ≤ Nat.card (a.val.family.points b)).trans hb'.2
  | projection n b f =>
    obtain ⟨V,base,fib,avoid⟩ := geom
    simp only [Candidate.compile]
    refine a.val.family.powers.represents_power V
      (fun c : Smaller (measure P) a => c.val.val.family) n _ _ base ?_ avoid occ
    intro i hi
    simp only [hi, ↓reduceDIte]
    exact fib ⟨i,hi⟩

theorem verified_count (read : Subtype P → ℕ → Candidate (Subtype P))
    (verify : Subtype P → ℕ → Bool)
    (existsCode : ∀ a, ∃ i, Candidate.accepts (measure P) read verify a i = true)
    (check : ∀ a i, verify a i = true → geometricStep P a (read a i))
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
      countFamilies (measure P) (Candidate.searched (measure P) read verify existsCode) a :=
  count_domain P _ (Candidate.searched_sound (measure P) read verify existsCode
    (fun x => x.val.family.occurs) (fun x i hi => geometric_compile P x _ (check x i hi))) a hb
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


