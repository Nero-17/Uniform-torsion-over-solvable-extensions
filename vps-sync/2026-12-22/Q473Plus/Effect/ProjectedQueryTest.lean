import Q473Plus.Effect.QueryProjection
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω Seed : Type} [Field k] [Field Ω] [Algebra k Ω]
    {W : ℕ → Type} (p : ∀ i, W (i+1) → W i)
    (width : ℕ → ℕ) (chart : ∀ i, Query R (Fin (width i)))
    (graph : ∀ i, Query R (Fin (width (i+1)) ⊕ Fin (width i)))
    (start : ∀ i, Seed → Query R (Fin (width i)))

open Q473Plus.Effect.Payload.GeometricFamily.Ranked

def projectedQuery (n : ℕ) (u : ℕ × Seed) (i : ℕ) :=
  let v := projectedCodes nextCode n u i
  imageQuery width chart graph start v.1 i v.2

def projectedSet (U : ∀ i, Seed → Set (W i)) (n : ℕ) (u : ℕ × Seed) (i : ℕ) :=
  let v := projectedCodes nextCode n u i
  imageSet p U v.1 i v.2

theorem projectedQuery_test (c : R → k)
    (point : ∀ i, (Fin (width i) → Ω) → W i → Prop)
    (U : ∀ i, Seed → Set (W i))
    (initial : ∀ i s x z, holds c (chart i) x → point i x z →
      (holds c (start i s) x ↔ z ∈ U i s))
    (sound : ∀ i x z, holds c (chart i) x → point i x z →
      ∀ y, holds c (graph i) (Sum.elim y x) → holds c (chart (i+1)) y →
        ∃ w, point (i+1) y w ∧ p i w = z)
    (lift : ∀ i x z, holds c (chart i) x → point i x z →
      ∀ w, p i w = z → ∃ y, holds c (graph i) (Sum.elim y x) ∧
        holds c (chart (i+1)) y ∧ point (i+1) y w)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (n : ℕ) (u : ℕ × Seed) (i : ℕ)
    (cover : ∀ z, ∃ x, holds c (chart i) x ∧ point i x z)
    (realize : ∀ x, holds c (chart i) x → ∃ z, point i x z)
    (q : Query R (Fin (width i))) (V : Set (W i))
    (hq : ∀ x z, holds c (chart i) x → point i x z → (holds c q x ↔ z ∈ V)) :
    solve (sameOnChart (chart i) q (projectedQuery width chart graph start n u i)) = true ↔
      V = projectedSet p U n u i := by
  refine chartSet_eq c solve correct (chart i) (point i) cover realize q _ V _ hq ?_
  intro x z hx hz
  let v := projectedCodes nextCode n u i
  exact imageQuery_spec p width chart graph start c point U initial sound lift v.1 i v.2 x z hx hz

end Q473Plus.Effect.Atlas.Query
