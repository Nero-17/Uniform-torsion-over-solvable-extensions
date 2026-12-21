import Q473SamplesBaseBound
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.samples_search_derived (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] (read : ℕ → Option (FiniteProof.Rule α))
    (occ : α → ℕ → Prop)
    (sound : ∀ i r, read i = some r →
      (∀ p ∈ r.premises, ∀ k, occ p.1 k → k ≤ p.2) →
      ∀ k, occ r.result.1 k → k ≤ r.result.2)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occ (tag i) k)
    (trees : ∀ i, ∃ d, Derives read (tag i, d))
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup (fun i => (FiniteProof.bound read (tag i) (trees i)).val) := by
  let B := Finset.univ.sup (fun i => (FiniteProof.bound read (tag i) (trees i)).val)
  have child (i : Option (Fin n)) (k : ℕ)
      (hk : (s.actualLabels h (some i)).family.occurs k) : k ≤ B := by
    exact (FiniteProof.correct read occ sound (tag i) (trees i) k (root i k hk)).trans
      (Finset.le_sup (f := fun j => (FiniteProof.bound read (tag j) (trees j)).val)
        (Finset.mem_univ i))
  have result := s.samplesCanonicalRealized h avoid B B (child none)
    (fun i => child (some i)) m hm
  rw [max_self] at result
  exact result

theorem Stage.samples_search_parsed (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occ (tag i) k)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (tag i, d))
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup (fun i => (FiniteProof.bound (readPlans (parseCode verify)) (tag i) (trees i)).val) := by
  let B := Finset.univ.sup (fun i => (FiniteProof.bound (readPlans (parseCode verify)) (tag i) (trees i)).val)
  have child (i : Option (Fin n)) (k : ℕ)
      (hk : (s.actualLabels h (some i)).family.occurs k) : k ≤ B := by
    exact (checkedPlans (parseCode verify) occ (parse_local verify occ safe) (tag i) (trees i) k (root i k hk)).trans
      (Finset.le_sup (f := fun j => (FiniteProof.bound (readPlans (parseCode verify)) (tag j) (trees j)).val)
        (Finset.mem_univ i))
  have result := s.samplesCanonicalRealized h avoid B B (child none)
    (fun i => child (some i)) m hm
  rw [max_self] at result
  exact result

#print axioms Stage.samples_search_parsed
#print axioms Stage.samples_search_derived
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

