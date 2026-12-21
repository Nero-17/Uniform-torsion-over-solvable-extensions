import Q04
import Q09

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.ordered_pool_from_bad_extensions_R09 {K R α k Ω : Type}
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
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (prefix : Fin indices.length → List ℕ)
    (short : ∀ j, (prefix j).length < n)
    (label : ∀ j, indices.get j = some ⟨(prefix j).length, short j⟩)
    (good : ∀ j, a.family.powers.good s.V points (prefix j).reverse)
    (cover : ∀ x : ↥pool, ∃ j, ¬ a.family.powers.good s.V points
      (prefix j ++ [x.val.val]).reverse) :
    pool.card ^ l ≤ (∑ j : Fin indices.length, min (bound (indices.get j))
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag (rep j)) (forest (rep j)).derives).val) ^ l := by
  classical
  let block := fun j => Finset.univ.filter fun x : Fin 1 → ↥pool =>
    ¬ a.family.powers.good s.V points (prefix j ++ [(x 0).val.val]).reverse
  have realized := s.q04_realize_bad_blocks h points hb pool indices block
    prefix short label good (fun _ => 0)
    (fun _ _ _ t ht => False.elim (ht (Subsingleton.elim t 0)))
    (fun _ x => (Finset.mem_filter.mp x.property).2)
  choose base valid embedding using realized
  let emb := fun j => Classical.choice (embedding j)
  let hit := fun (j : Fin indices.length) (x : Fin 1 → ↥pool)
      (u : Spec (CommRingCat.of K) ⟶
        (s.actualLabels h (some (indices.get j))).family.B)
      (y : (s.actualLabels h (some (indices.get j))).family.points u) =>
    ∃ hx : x ∈ block j, u = base j ∧ HEq y (emb j ⟨x, hx⟩)
  refine Nat.pow_le_pow_left ?_ l
  rw [← pow_one pool.card]
  refine s.ordered_sample_choice_Q09 h c ho hs tag root forest indices rep
    same bound indexed pool hit ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨j, hx⟩ := cover (x 0)
    have mem : x ∈ block j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    exact ⟨j, base j, emb j ⟨x, mem⟩, mem, rfl, HEq.rfl⟩
  · rintro j x u y ⟨_, eq, _⟩
    rw [eq]
    exact valid j
  · rintro j x x' u v y z ⟨_, hu, _⟩ ⟨_, hv, _⟩
    exact hu.trans hv.symm
  · rintro j x x' u y ⟨hx, _, hy⟩ ⟨hx', _, hz⟩
    exact congrArg Subtype.val
      ((emb j).injective (eq_of_heq (hy.symm.trans hz)))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

