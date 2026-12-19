import Q473.Height.Slices
import Q473.Height.Counting

/-!
# From the fiber-power argument to points over fields of bounded degree

An extension is indexed by t. Its embeddings are a transitive G-set.
For each positive degree, a rational parameter realizes the equivariant
tuples as points in the corresponding fiber. An injection suffices.
-/

namespace Q473.Height

universe u v

variable (G : Type*) [Group G] {Y : Type*} [MulAction G Y]
    {L : Type*} (embeddings : L → Type*) [∀ t, Fintype (embeddings t)]
    [∀ t, MulAction G (embeddings t)]

/-- Point counts in a single restriction-of-scalars family. -/
theorem weilTuples_bound_of_slices (e : ℕ) {X : ℕ → Type u}
    [∀ n, TopologicalSpace (X n)] (T : SliceTower.{u,v} X)
    (hbase : T.ProperBaseBounds) (hslices : T.ProperSliceBounds)
    (hopen : ∀ n, IsOpenMap (T.forget n))
    (hpower : ∃ n, ¬ Dense (T.rational n))
    (parameters : ∀ t : L, Fintype.card (embeddings t) = e →
      ∃ b ∈ T.rational 0, Nonempty (↥(weilTuples G (embeddings t) Y) ↪ T.points b)) :
    ∃ bound : ℕ, ∀ t : L, Fintype.card (embeddings t) = e →
      PointBound ↥(weilTuples G (embeddings t) Y) bound := by
  obtain ⟨bound, hbound⟩ := T.uniformBound_of_not_dense hbase hslices hopen hpower
  refine ⟨bound, ?_⟩
  intro t ht
  obtain ⟨b, hb, ⟨realize⟩⟩ := parameters t ht
  exact PointBound.of_injective (hbound b hb) realize realize.injective

/-- The geometric hypotheses are needed only in positive degrees. The
parameter set may include infinitely many extensions of any such degree. -/
theorem bounded_degree_points_of_slices
    (chosen : ∀ t, embeddings t)
    (transitive : ∀ t, ∀ i : embeddings t, ∃ g : G, g • chosen t = i)
    (degree : ℕ)
    (X : ∀ e : Fin (degree + 1), 0 < e.val → ℕ → Type u)
    [∀ e he n, TopologicalSpace (X e he n)]
    (T : ∀ e he, SliceTower.{u,v} (X e he))
    (hbase : ∀ e he, (T e he).ProperBaseBounds)
    (hslices : ∀ e he, (T e he).ProperSliceBounds)
    (hopen : ∀ e he n, IsOpenMap ((T e he).forget n))
    (hpower : ∀ e he, ∃ n, ¬ Dense ((T e he).rational n))
    (parameters : ∀ e he, ∀ t : L, Fintype.card (embeddings t) = e.val →
      ∃ b ∈ (T e he).rational 0,
        Nonempty (↥(weilTuples G (embeddings t) Y) ↪ (T e he).points b)) :
    ∃ bound : ℕ, ∀ t : L, Fintype.card (embeddings t) ≤ degree →
      PointBound ↥(stabilizerPoints G (embeddings t) Y (chosen t)) bound := by
  apply bounded_degree_points G embeddings chosen transitive degree
  intro e
  by_cases he : 0 < e.val
  · exact weilTuples_bound_of_slices G embeddings e.val (T e he)
      (hbase e he) (hslices e he) (hopen e he) (hpower e he) (parameters e he)
  · refine ⟨0, ?_⟩
    intro t ht
    have hpos : 0 < Fintype.card (embeddings t) :=
      Fintype.card_pos_iff.mpr ⟨chosen t⟩
    exact (he (ht ▸ hpos)).elim

end Q473.Height
