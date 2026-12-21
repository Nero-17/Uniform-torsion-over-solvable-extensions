import Q473HilbertAtlasRankUniversal
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
attribute [local instance] specializationOrder

theorem hilbertLocalRank473 {X : Type} [PartialOrder X] (d : ℕ)
    (bound : ∀ (n : ℕ) (c : Fin (n + 1) → X), StrictMono c → n ≤ d) :
    ∃ rank : X → Fin (d + 1), StrictMono rank := by
  classical
  let reached (x : X) (n : ℕ) :=
    ∃ c : Fin (n + 1) → X, StrictMono c ∧ c (Fin.last n) = x
  have zero (x : X) : reached x 0 := by
    refine ⟨fun _ => x, ?_, rfl⟩
    intro i j hij
    exact False.elim (hij.ne (Fin.ext (by omega)))
  have step {x y : X} {n : ℕ} (hx : reached x n) (hxy : x < y) :
      reached y (n + 1) := by
    obtain ⟨c, hc, hend⟩ := hx
    let e : Fin (n + 1 + 1) → X := fun i =>
      if h : i.val < n + 1 then c ⟨i.val, h⟩ else y
    refine ⟨e, ?_, ?_⟩
    · intro i j hij
      have hij' : i.val < j.val := hij
      have hi : i.val < n + 1 := by omega
      dsimp only [e]
      rw [dif_pos hi]
      by_cases hj : j.val < n + 1
      · rw [dif_pos hj]
        exact hc (show (⟨i.val, hi⟩ : Fin (n + 1)) < ⟨j.val, hj⟩ from hij')
      · rw [dif_neg hj]
        have hle : c ⟨i.val, hi⟩ ≤ c (Fin.last n) := hc.monotone (Fin.le_last _)
        rw [hend] at hle
        exact lt_of_le_of_lt hle hxy
    · simp [e]
  let S (x : X) := (Finset.range (d + 1)).filter (reached x)
  have mem (x : X) (n : ℕ) : n ∈ S x ↔ reached x n := by
    constructor
    · intro hn
      exact (Finset.mem_filter.mp hn).2
    · intro hn
      have nd : n ≤ d := by
        obtain ⟨c, hc, _⟩ := hn
        exact bound n c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le nd), hn⟩
  have ne (x : X) : (S x).Nonempty := ⟨0, (mem x 0).mpr (zero x)⟩
  let m (x : X) := (S x).max' (ne x)
  have hm (x : X) : reached x (m x) := (mem x _).mp (Finset.max'_mem _ _)
  have hle (x : X) : m x ≤ d := by
    obtain ⟨c, hc, _⟩ := hm x
    exact bound _ c hc
  refine ⟨fun x => ⟨m x, Nat.lt_succ_of_le (hle x)⟩, ?_⟩
  intro x y hxy
  change m x < m y
  have hnext : m x + 1 ∈ S y := (mem y _).mpr (step (hm x) hxy)
  exact Finset.le_max' _ _ hnext

theorem hilbertOpenRank473 {Y : Scheme.{0}} (V : Y.OpenCover.{0}) (d : ℕ)
    (bound : ∀ i (n : ℕ) (c : Fin (n + 1) → V.X i), StrictMono c → n ≤ d) :
    ∃ r : Y → Fin (d + 1), StrictMono r := by
  classical
  choose localRank strict using fun i => hilbertLocalRank473 d (bound i)
  let rank (i : V.I₀) (y : Y) : Fin (d + 1) :=
    if h : y ∈ Set.range (V.f i) then localRank i h.choose else 0
  have agrees (i : V.I₀) (x : V.X i) : rank i (V.f i x) = localRank i x := by
    have h : V.f i x ∈ Set.range (V.f i) := ⟨x, rfl⟩
    dsimp only [rank]
    rw [dif_pos h]
    exact congrArg (localRank i) ((V.f i).isOpenEmbedding.injective h.choose_spec)
  apply hilbertAtlasRank473 V rank
  intro i a ha b hb hab
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [agrees, agrees]
  apply strict i
  have hs : V.f i y ⤳ V.f i x := hab.le
  have hle : y ⤳ x := by
    rw [specializes_iff_mem_closure, mem_closure_iff] at hs ⊢
    intro O hO hx
    obtain ⟨b, ⟨a, ha, hab'⟩, hb⟩ :=
      hs (V.f i '' O) ((V.f i).isOpenEmbedding.isOpenMap O hO) ⟨x, hx, rfl⟩
    have hay := (V.f i).isOpenEmbedding.injective (hab'.trans (Set.mem_singleton_iff.mp hb))
    exact ⟨a, ha, Set.mem_singleton_iff.mpr hay⟩
  exact lt_of_le_of_ne hle (fun he => hab.ne (congrArg (V.f i) he))
end Q473Plus.Effect.Payload
