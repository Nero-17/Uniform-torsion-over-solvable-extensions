import P04
import P06
import P09

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.ordered_sample_choice_Q09 {K R α k Ω : Type}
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
    (hit : ∀ j : Fin indices.length, (Fin l → ↥pool) →
      ∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some (indices.get j))).family.B,
      (s.actualLabels h (some (indices.get j))).family.points b → Prop)
    (cover : ∀ x, ∃ j b y, hit j x b y)
    (valid : ∀ j x b y, hit j x b y →
      (s.actualLabels h (some (indices.get j))).family.valid b)
    (common : ∀ j x x' b b' y y', hit j x b y → hit j x' b' y' → b = b')
    (recover : ∀ j x x' b y, hit j x b y → hit j x' b y → x = x') :
    pool.card ^ l ≤ ∑ j : Fin indices.length, min (bound (indices.get j))
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag (rep j)) (forest (rep j)).derives).val := by
  classical
  let block := fun j => Finset.univ.filter fun x => ∃ b y, hit j x b y
  have covered : ∀ x, ∃ j, x ∈ block j := by
    intro x
    obtain ⟨j, b, y, hy⟩ := cover x
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, y, hy⟩⟩
  have repeated := s.repeated_tag_bound_P06 h c ho hs tag root forest indices rep same
  rw [← Fintype.card_coe pool, ← Fintype.card_fin l, ← Fintype.card_fun]
  apply sample_position_block_sum block _ covered
  intro j
  by_cases hj : (block j).Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hj, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨x₀, hx₀⟩ := hj
  obtain ⟨b, y₀, hy₀⟩ := (Finset.mem_filter.mp hx₀).2
  have hb := valid j x₀ b y₀ hy₀
  have witness : ∀ x : ↥(block j), ∃ y, hit j x.val b y := by
    intro x
    obtain ⟨b', y', hy'⟩ := (Finset.mem_filter.mp x.property).2
    have eq := common j x.val x₀ b' b y' y₀ hy' hy₀
    subst b'
    exact ⟨y', hy'⟩
  let emb : ↥(block j) ↪ (s.actualLabels h (some (indices.get j))).family.points b :=
    { toFun := fun x => Classical.choose (witness x)
      inj' := by
        intro x x' eq
        apply Subtype.ext
        have hy := Classical.choose_spec (witness x)
        change Classical.choose (witness x) = Classical.choose (witness x') at eq
        rw [eq] at hy
        exact recover j _ _ b _ hy (Classical.choose_spec (witness x')) }
  apply le_min
  · have card := indexed (indices.get j) b hb ↥(block j) emb 1
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, pow_one] using card
  · apply repeated j
    refine ⟨b, hb, ⟨?_⟩⟩
    exact (Fintype.equivFinOfCardEq (Fintype.card_coe (block j))).symm.toEmbedding.trans emb

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
