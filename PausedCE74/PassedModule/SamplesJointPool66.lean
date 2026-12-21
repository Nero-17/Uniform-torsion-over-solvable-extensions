import SearchChart
import SamplesPrefixStop
import Q473SamplesSeedBlockedPathCounts

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query

theorem samplesChartSubpool66 {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω]
    {p r m : ℕ} (c : R → k) (chart : α → Query R (Fin r ⊕ Fin p))
    (x : Fin p → Ω) (v : Fin m → Fin r → Ω) (hv : Function.Injective v)
    (pool : α → Finset (Fin m))
    (cert : ∀ a, ∀ i ∈ pool a, Atlas.Query.holds c (chart a) (Sum.elim (v i) x)) :
    ∀ a, ∀ t ≤ (pool a).card, chartOccurs c chart Ω a t := by
  intro a t ht
  let order : Fin (pool a).card ≃ ↥(pool a) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (pool a))).symm
  let q : Fin t → Fin (pool a).card := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩
  have hq : Function.Injective q := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin (pool a).card => z.val) h)
  exact ⟨x, fun i => v (order (q i)).val,
    hv.comp (Subtype.val_injective.comp (order.injective.comp hq)),
    fun i => cert a _ (order (q i)).property⟩

theorem fixedChildBase66 {m : ℕ} {I : Type} {B : I → Type}
    (P : Fin m → ∀ i, B i → Prop)
    (cover : ∀ j, ∃ i, ∃ x, P j i x)
    (same : ∀ j k i x y, P j i x → P k i y → x = y) :
    ∃ tag : Fin m → I, ∀ i, (∃ j, tag j = i) →
      ∃ x : B i, ∀ j, tag j = i → P j i x := by
  classical
  let tag := fun j => Classical.choose (cover j)
  refine ⟨tag, ?_⟩
  intro i used
  have atTag : ∀ j, tag j = i → ∃ x, P j i x := by
    intro j hj
    rw [← hj]
    exact Classical.choose_spec (cover j)
  obtain ⟨j,hj⟩ := used
  obtain ⟨x,hx⟩ := atTag j hj
  refine ⟨x, ?_⟩
  intro k hk
  obtain ⟨y,hy⟩ := atTag k hk
  rw [same j k i x y hx hy]
  exact hy
end Q473Plus.Effect.FiniteProof

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.orderedActualBadLevel66 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m l : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (u : Fin l → Fin m) (t : ℕ) (le : t ≤ l) (ht : t < n)
    (good : a.family.powers.good s.V points
      ((List.ofFn (fun j => (u j).val)).take t).reverse) :
    (s.actualLabels h (some (some ⟨t, ht⟩))).family.occurs
      ((Finset.range m).filter (fun x => ¬ a.family.powers.good s.V points
        (((List.ofFn (fun j => (u j).val)).take t) ++ [x]).reverse)).card := by
  let xs := (List.ofFn (fun j => (u j).val)).take t
  have len : xs.length = t := by simp [xs, List.length_take, min_eq_left le]
  have hit := s.appendBadActual h points hb xs (lt_of_eq_of_lt len ht) good
  have idx : (⟨xs.length, lt_of_eq_of_lt len ht⟩ : Fin n) = ⟨t, ht⟩ := Fin.ext len
  rw [idx] at hit
  exact hit

theorem Stage.terminalPool66 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (xs : List ℕ) (le : xs.length ≤ n)
    (good : a.family.powers.good s.V points xs.reverse) :
    ∃ (ys : List ℕ) (hi : ys.length < n), xs <+: ys ∧
      a.family.powers.good s.V points ys.reverse ∧
      (∀ x < k, ¬ a.family.powers.good s.V points (ys ++ [x]).reverse) ∧
      (s.actualLabels h (some (some ⟨ys.length, hi⟩))).family.occurs k ∧
      ∀ (D : Finset (Fin n)) (cost : Fin n → ℕ), ⟨ys.length,hi⟩ ∈ D →
        (∀ i ∈ D, ∀ m, (s.actualLabels h (some (some i))).family.occurs m → m ≤ cost i) →
        k ≤ D.sup cost := by
  obtain ⟨ys,hi,hp,hg,stop,actual⟩ := s.prefixStop h points hb avoid xs le good
  refine ⟨ys,hi,hp,hg,stop,actual,?_⟩
  intro D cost mem fc
  exact (fc ⟨ys.length,hi⟩ mem k actual).trans (Finset.le_sup (f := cost) mem)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

