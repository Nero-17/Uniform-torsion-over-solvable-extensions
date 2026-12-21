import Q473MarkedPullbackClopen
import Q473Plus.Volume.Cartier

namespace Q473Plus.Volume

open Set

variable {X I : Type*} [TopologicalSpace X] [Finite I]

theorem marked_cartier_opens (D : Set X) (C : I → Set X) (m : Set I)
    (closed : ∀ i, IsClosed (C i))
    (cover : ∀ x ∈ D, ∃ i, x ∈ C i)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      (Subtype.val : D → X) ⁻¹' U = markedPullbackPart D C m ∧
      Disjoint (U ∩ V) D ∧
      (Subtype.val : D → X) ⁻¹' V = (markedPullbackPart D C m)ᶜ := by
  classical
  let S (a : Set I) : Set X := ⋃ i : a, C i.val
  have hc (a : Set I) : IsClosed (S a) :=
    isClosed_iUnion_of_finite fun i => closed i.val
  have hd : Disjoint (S m) (S mᶜ) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (sep i.val j.val (fun e => j.property (e ▸ i.property))) hi hj
  have hp (a : Set I) : (Subtype.val : D → X) ⁻¹' S a = markedPullbackPart D C a := by
    ext x
    simp only [S, markedPullbackPart, mem_preimage, mem_iUnion]
  refine ⟨(S mᶜ)ᶜ, (S m)ᶜ, (hc _).isOpen_compl, (hc _).isOpen_compl, ?_, ?_, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ S m
    · exact Or.inl (fun h' => Set.disjoint_left.mp hd h h')
    · exact Or.inr h
  · rw [preimage_compl, hp, ← markedPullbackPart_compl D C m cover sep, compl_compl]
  · apply Set.disjoint_left.mpr
    intro x hx hD
    obtain ⟨i, hi⟩ := cover x hD
    by_cases h : i ∈ m
    · exact hx.2 (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
    · exact hx.1 (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
  · rw [preimage_compl, hp]

theorem marked_cartier_local_equations {R : X → Type*} [∀ x, CommRing (R x)]
    (D U V : Set X) (away : Disjoint (U ∩ V) D)
    (f : ∀ x, R x) (regular : ∀ x, Function.Injective (fun a : R x => f x * a))
    (support : ∀ x, x ∈ D ↔ ¬ IsUnit (f x)) :
    (∀ x ∈ U, Function.Injective (fun a : R x => f x * a)) ∧
    (∀ x ∈ V, Function.Injective (fun a : R x => (1 : R x) * a)) ∧
    (∀ x ∈ U ∩ V, IsUnit (f x)) ∧
    (∀ x ∈ U ∩ V, ∀ j : ℕ, Ideal.span ({f x ^ j} : Set (R x)) = ⊤) := by
  classical
  have hu : ∀ x ∈ U ∩ V, IsUnit (f x) := by
    intro x hx
    exact Classical.byContradiction fun h => Set.disjoint_left.mp away hx ((support x).mpr h)
  refine ⟨fun x _ => regular x, ?_, hu, ?_⟩
  · intro x _ a b h
    simpa only [one_mul] using h
  · intro x hx j
    exact Ideal.span_singleton_eq_top.mpr ((hu x hx).pow j)

theorem marked_cartier_overlap_vanishing {A R : Type} [AddCommGroup A] [Module ℂ A]
    [CommRing R] [Algebra ℂ R] (chart : A →ₗ[ℂ] R) (f : R) (hf : IsUnit f) (j : ℕ) :
    Cartier.vanishing chart f j = Cartier.vanishing chart 1 j := by
  ext s
  change f ^ j ∣ chart s ↔ (1 : R) ^ j ∣ chart s
  exact iff_of_true ((hf.pow j).dvd _) ((isUnit_one.pow j).dvd _)

end Q473Plus.Volume
