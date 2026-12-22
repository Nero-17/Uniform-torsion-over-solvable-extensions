import Q473Plus.Effect.ProjectedCodes
import Q473Plus.Effect.SetCheck

namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω Seed : Type} [Field k] [Field Ω] [Algebra k Ω]
    {W : ℕ → Type} (p : ∀ i, W (i+1) → W i)
    (width : ℕ → ℕ) (chart : ∀ i, Query R (Fin (width i)))
    (graph : ∀ i, Query R (Fin (width (i+1)) ⊕ Fin (width i)))
    (start : ∀ i, Seed → Query R (Fin (width i)))

def stepImage {m n : ℕ} (source : Query R (Fin m))
    (edge : Query R (Fin m ⊕ Fin n)) (q : Query R (Fin m)) : Query R (Fin n) :=
  .some m (.both edge (rename Sum.inl (.both source q)))

theorem stepImage_spec {m n : ℕ} (c : R → k) (source : Query R (Fin m))
    (edge : Query R (Fin m ⊕ Fin n)) (q : Query R (Fin m)) (x : Fin n → Ω) :
    holds c (stepImage source edge q) x ↔
      ∃ y, holds c edge (Sum.elim y x) ∧ holds c source y ∧ holds c q y := by
  simp only [stepImage,holds,holds_rename]
  rfl

def imageQuery : ℕ → ∀ i, Seed → Query R (Fin (width i))
  | 0, i, s => start i s
  | j+1, i, s => stepImage (chart (i+1)) (graph i) (imageQuery j (i+1) s)

def imageSet (U : ∀ i, Seed → Set (W i)) : ℕ → ∀ i, Seed → Set (W i)
  | 0, i, s => U i s
  | j+1, i, s => p i '' imageSet U j (i+1) s

def nextCode (_ : ℕ) (v : ℕ × Seed) := (v.1+1,v.2)

theorem nextCode_spec (U : ∀ i, Seed → Set (W i)) (i : ℕ) (v : ℕ × Seed) :
    imageSet p U (nextCode i v).1 i (nextCode i v).2 =
    p i '' imageSet p U v.1 (i+1) v.2 := by
  simp [nextCode,imageSet]

theorem imageQuery_spec (c : R → k)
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
    (j i : ℕ) (s : Seed) (x : Fin (width i) → Ω) (z : W i)
    (hx : holds c (chart i) x) (hz : point i x z) :
    holds c (imageQuery width chart graph start j i s) x ↔ z ∈ imageSet p U j i s := by
  induction j generalizing i with
  | zero => exact initial i s x z hx hz
  | succ j ih =>
    rw [imageQuery,imageSet,stepImage_spec]
    constructor
    · rintro ⟨y,he,hy,hq⟩
      obtain ⟨w,hw,fw⟩ := sound i x z hx hz y he hy
      exact ⟨w,(ih _ y w hy hw).mp hq,fw⟩
    · rintro ⟨w,hw,fw⟩
      obtain ⟨y,he,hy,hp⟩ := lift i x z hx hz w fw
      exact ⟨y,he,hy,(ih _ y w hy hp).mpr hw⟩
end Q473Plus.Effect.Atlas.Query
