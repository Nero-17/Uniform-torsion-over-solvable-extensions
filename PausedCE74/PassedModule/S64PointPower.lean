import Q09
import P04
import P06
import P09

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.point_cover_power_S64 {K R α k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra k Ω] [DecidableEq α] [Encodable α]
    {a : Ranked K} {n p r : ℕ} (s : Stage a n) (h : s.Valid)
    {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (forest : ∀ i, SeedChartTree one solve chart (tag i))
    (indices : List (Option (Fin n))) (rep : Fin indices.length → Option (Fin n))
    (same : ∀ j, tag (indices.get j) = tag (rep j))
    (bound : Option (Fin n) → ℕ)
    (indexed : ∀ e : Option (Fin n),
      let child := (s.actualLabels h (some e)).family
      ∀ b : Spec (CommRingCat.of K) ⟶ child.B, child.valid b →
        ∀ (J : Type) [Fintype J], (J ↪ child.points b) →
          ∀ d : ℕ, Fintype.card (Fin d → J) ≤ bound e ^ d)
    {m l : ℕ} (pool : Finset (Fin m))
    (hit : ∀ j : Fin indices.length, ↥pool →
      ∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some (indices.get j))).family.B,
      (s.actualLabels h (some (indices.get j))).family.points b → Prop)
    (cover : ∀ x, ∃ j b y, hit j x b y)
    (valid : ∀ j x b y, hit j x b y →
      (s.actualLabels h (some (indices.get j))).family.valid b)
    (common : ∀ j x x' b b' y y', hit j x b y → hit j x' b' y' → b = b')
    (recover : ∀ j x x' b y, hit j x b y → hit j x' b y → x = x') :
    pool.card ^ l ≤ (∑ j : Fin indices.length, min (bound (indices.get j))
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag (rep j)) (forest (rep j)).derives).val) ^ l := by
  have single := s.ordered_sample_choice_Q09 h c ho hs tag root forest indices rep
    same bound indexed (l := 1) pool
    (fun j x b y => hit j (x 0) b y)
    (fun x => cover (x 0))
    (fun j x b y hx => valid j (x 0) b y hx)
    (fun j x z b d y w hx hz => common j (x 0) (z 0) b d y w hx hz)
    (by
      intro j x z b y hx hz
      have eq := recover j (x 0) (z 0) b y hx hz
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      exact eq)
  rw [pow_one] at single
  exact Nat.pow_le_pow_left single l

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
