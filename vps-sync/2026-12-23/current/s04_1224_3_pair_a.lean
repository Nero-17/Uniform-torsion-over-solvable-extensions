import Mathlib

namespace Q473.CE74.FrameAtlas1224

/-- I indexes regular local frame formulas, P is the space of marked
presentations and G acts by projective changes of coordinates.  The
reference presentation at a point need not vary regularly. -/
structure Family (X I G P : Type) [TopologicalSpace X] [Group G] [MulAction G P] where
  domain : I → Set X
  opens : ∀ i, IsOpen (domain i)
  localFrame : ∀ x, ∃ i, x ∈ domain i
  reference : X → P
  frame : I → X → G
  classify : P → X
  universal : ∀ x, classify (reference x) = x
  invariant : ∀ (g : G) p, classify (g • p) = classify p
  complete : ∀ p, ∃ g : G, g • reference (classify p) = p

variable {X I G P : Type} [TopologicalSpace X] [Group G] [MulAction G P]
  (F : Family X I G P)

def chart (i : I) (x : X) := F.frame i x • F.reference x

def change (i j : I) (x : X) := F.frame j x * (F.frame i x)⁻¹

theorem finite_atlas [CompactSpace X] [Encodable I] :
    ∃ (n : ℕ) (L : List I), (Encodable.decode n : Option (List I)) = some L ∧
      (∀ x, ∃ i ∈ L, x ∈ F.domain i) ∧
      (∀ i j x, change F i j x • chart F i x = chart F j x) ∧
      (∀ i j k x, change F j k x * change F i j x = change F i k x) ∧
      (∀ p : P, ∃! x, ∃ i ∈ L, x ∈ F.domain i ∧ ∃ g : G, g • chart F i x = p) := by
  classical
  have cover : Set.univ ⊆ ⋃ i, F.domain i :=
    fun x _ => Set.mem_iUnion.mpr (F.localFrame x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover F.domain F.opens cover
  have hc : ∀ x, ∃ i ∈ s.toList, x ∈ F.domain i := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨h, hx⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, Finset.mem_toList.mpr h, hx⟩
  refine ⟨Encodable.encode s.toList, s.toList, Encodable.encodek _, hc, ?_, ?_, ?_⟩
  · intro i j x
    simp [change, chart, mul_smul]
  · intro i j k x
    simp [change, mul_assoc]
  · intro p
    obtain ⟨i, hi, hx⟩ := hc (F.classify p)
    obtain ⟨g, hg⟩ := F.complete p
    refine ⟨F.classify p, ⟨i, hi, hx, g * (F.frame i (F.classify p))⁻¹, ?_⟩, ?_⟩
    · simpa [chart, mul_smul] using hg
    · rintro y ⟨j, _, _, a, ha⟩
      exact (F.universal y).symm.trans ((F.invariant (F.frame j y) (F.reference y)).symm.trans
        ((F.invariant a (chart F j y)).symm.trans (congrArg F.classify ha)))

end Q473.CE74.FrameAtlas1224
#print axioms Q473.CE74.FrameAtlas1224.finite_atlas
