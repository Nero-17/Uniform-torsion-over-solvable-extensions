import Mathlib

namespace Q473.CE74.Pair1224A

/-- The two finite affine covers may be different. On each intersection
the supplied local data represent both the chart coordinates and the
entries of a projective change of coordinates. -/
theorem enumerate_overlaps
    {K X I J C D : Type*} [Field K] [Fintype I] [Fintype J]
    [Fintype D] [DecidableEq D]
    (U : I → Set X) (V : J → Set X)
    (hu : ∀ x, ∃ i, x ∈ U i) (hv : ∀ x, ∃ j, x ∈ V j)
    (regular : Set X → (X → K) → Prop)
    (f : X → C → K) (M : X → Matrix D D K)
    (data : ∀ i j, ∃ p q : C ⊕ (D × D) → X → K,
      (∀ c, regular (U i ∩ V j) (p c) ∧ regular (U i ∩ V j) (q c)) ∧
      ∀ x ∈ U i ∩ V j, IsUnit (M x) ∧
        ∀ c, q c x ≠ 0 ∧
          Sum.elim (f x) (fun d : D × D => M x d.1 d.2) c * q c x = p c x) :
    ∃ (L : Finset (I × J)) (P Q : I × J → C ⊕ (D × D) → X → K),
      (∀ x, ∃ a ∈ L, x ∈ U a.1 ∩ V a.2) ∧
      (∀ a ∈ L, ∀ c, regular (U a.1 ∩ V a.2) (P a c) ∧
        regular (U a.1 ∩ V a.2) (Q a c)) ∧
      ∀ a ∈ L, ∀ x ∈ U a.1 ∩ V a.2,
        (∃ B, M x * B = 1 ∧ B * M x = 1) ∧
        ∀ c, Q a c x ≠ 0 ∧
          Sum.elim (f x) (fun d : D × D => M x d.1 d.2) c = P a c x / Q a c x := by
  classical
  choose p q h using data
  refine ⟨Finset.univ, fun a => p a.1 a.2, fun a => q a.1 a.2, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hu x
    obtain ⟨j, hj⟩ := hv x
    exact ⟨(i, j), Finset.mem_univ _, hi, hj⟩
  · intro a _
    exact (h a.1 a.2).1
  · intro a _ x hx
    obtain ⟨hu', hf⟩ := (h a.1 a.2).2 x hx
    refine ⟨?_, fun c => ⟨(hf c).1, (eq_div_iff (hf c).1).2 (hf c).2⟩⟩
    obtain ⟨u, eu⟩ := hu'
    rw [← eu]
    exact ⟨↑(u⁻¹), u.val_inv, u.inv_val⟩

end Q473.CE74.Pair1224A
