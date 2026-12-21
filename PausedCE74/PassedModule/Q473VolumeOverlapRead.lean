import Q473VolumeFaithfulRead
open Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_overlap_generic_cover {ι K : Type} {m : ℕ}
    [Field K] [Algebra ℂ K] (X : Resolution ι m) (generic : X.A →ₗ[ℂ] K)
    (embed : ∀ i, X.R i →+* K) (frame : X.I → Kˣ)
    (chartRead : ∀ i a, generic a = embed i (X.chart i a) * (frame i : K) ^ m)
    (O : X.I → X.I → Type) (readOverlap : ∀ i j, O i j → K)
    (inj : ∀ i j, Function.Injective (readOverlap i j))
    (res : ∀ i j, X.R i → O i j) (other : ∀ i j, X.R j → O i j)
    (left : ∀ i j c, readOverlap i j (res i j c) = embed i c * (frame i : K)^m)
    (right : ∀ i j c, readOverlap i j (other i j c) = embed j c * (frame j : K)^m)
    (glue : ∀ c : ∀ i, X.R i, (∀ i j, res i j (c i) = other i j (c j)) →
      ∃ a : X.A, ∀ i, X.chart i a = c i)
    (L : Submodule ℂ K)
    (hl : ∀ t : L, ∀ i, ∃ c : X.R i, embed i c * (frame i : K)^m = t.val) :
    L ≤ LinearMap.range generic := by
  intro t ht
  choose c hc using hl ⟨t, ht⟩
  obtain ⟨a, ha⟩ := glue c (by
    intro i j
    apply inj i j
    rw [left, right, hc i, hc j])
  obtain ⟨j, _⟩ := X.faithful
  exact ⟨a, (chartRead (X.center j) a).trans (by rw [ha]; exact hc _)⟩

end Q473Plus.Cad
