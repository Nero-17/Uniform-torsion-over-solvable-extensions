import SamplesEmitPoints
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
open scoped Classical

theorem Stage.emit_terminal_certificate {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (hi : xs.length < n)
    (hPrefix : ∀ j ≤ xs.length, a.family.powers.good s.V points (xs.take j).reverse)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ m, occ x m → sampleCheck occ m u)
    (tag : α)
    (root : ∀ m, (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs m →
      occ tag m)
    (u : Instruction α) (t : ℕ) (yes : verify tag u t = true)
    (below : ∀ y ∈ (plans u).flatMap support,
      ∃ d, Derives (readPlans (parseCode verify)) (y,d)) :
    ∀ _ : xs.length + 1 = n,
    let read := readPlans (parseCode verify)
    let B := (FiniteProof.bound read tag (emit_code verify tag u t yes below)).val
    Derives read (tag,B) ∧
    (∀ m, occ tag m → m ≤ B) ∧
    (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs k ∧
    occ tag k ∧ k ≤ B := by
  intro last read B
  have tree := emit_code verify tag u t yes below
  have all : ∀ m, occ tag m → m ≤ B :=
    checkedPlans (parseCode verify) occ (parse_local verify occ safe) tag tree
  have good : a.family.powers.good s.V points xs.reverse := by
    simpa using hPrefix xs.length le_rfl
  have actual := s.appendBadActual h points hb xs hi good
  have full : (Finset.range k).filter (fun x =>
      ¬ a.family.powers.good s.V points (xs ++ [x]).reverse) = Finset.range k := by
    apply Finset.filter_true_of_mem
    intro x _
    rintro ⟨hx, hit⟩
    have top : ∀ j, j = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W j,
        z ≫ a.family.powers.q j ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V j := by
      rintro _ rfl
      exact avoid
    exact top _ (by simpa using last : (xs ++ [x]).reverse.length = n)
      (a.family.powers.tuple points (xs ++ [x]).reverse hx).val
      (by rw [← Category.assoc, (a.family.powers.tuple points (xs ++ [x]).reverse hx).property, hb.1]) hit
  rw [full, Finset.card_range] at actual
  exact ⟨(FiniteProof.bound read tag tree).property, all, actual, root k actual,
    all k (root k actual)⟩

#print axioms Stage.emit_terminal_certificate
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
