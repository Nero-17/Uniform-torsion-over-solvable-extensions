import Mathlib

open MeasureTheory Set Filter
namespace Q473.CE74.FixedSheets
universe u

/-- Data from slicing a nonzero chart equation. In the step, the
exceptional set can be taken to be the zero locus of one nonzero
coefficient. The one-variable zero theorem supplies countability. -/
inductive Sliced : {X : Type u} → [m : MeasurableSpace X] →
    Measure X → Set X → Prop where
  | line {X : Type u} [MeasurableSpace X] (μ : Measure X)
      [NullSingletonClass μ] {Z : Set X} (hc : Z.Countable) : Sliced μ Z
  | step {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [NullSingletonClass ν]
      {Z : Set (X × Y)} {B : Set X} (hm : MeasurableSet Z)
      (lower : Sliced μ B)
      (fibers : ∀ x ∉ B, (Prod.mk x ⁻¹' Z).Countable) :
      Sliced (μ.prod ν) Z

theorem Sliced.null {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {Z : Set X} (h : Sliced μ Z) : μ Z = 0 := by
  induction h with
  | line μ hc => exact hc.measure_zero μ
  | step μ ν hm lower fibers ih =>
    apply Measure.measure_prod_null_of_ae_null hm
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp ih] with x hx
    exact (fibers x hx).measure_zero ν

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (H : Subgroup G) (γ : G)

def locus : Set G := {g | g⁻¹ * γ * g ∈ H}

/-- On a chart where some equation is nonzero, absolute continuity
transfers the product-measure null set back to Haar measure. -/
def ChartBound (U : Set G) : Prop :=
  ∃ (X : Type u) (m : MeasurableSpace X) (ν : Measure X) (Z : Set X),
    Sliced ν Z ∧ (ν Z = 0 → μ (locus H γ ∩ U) = 0)

theorem positive_open (U : ℕ → Set G)
    (cover : locus H γ ⊆ ⋃ i, U i)
    (charts : ∀ i, IsOpen (U i) ∧
      (U i ⊆ locus H γ ∨ ChartBound μ H γ (U i)))
    (hp : 0 < μ (locus H γ)) :
    ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ ∀ g ∈ V, g⁻¹ * γ * g ∈ H := by
  by_contra h
  have hz : ∀ i, μ (locus H γ ∩ U i) = 0 := by
    intro i
    obtain ⟨ho, hs | hb⟩ := charts i
    · by_cases hn : (U i).Nonempty
      · exact (h ⟨U i, ho, hn, fun _ hg => hs hg⟩).elim
      · rw [Set.not_nonempty_iff_eq_empty.mp hn, inter_empty, measure_empty]
    · obtain ⟨X, m, ν, Z, sliced, transfer⟩ := hb
      exact transfer sliced.null
  apply hp.ne'
  refine measure_mono_null ?_ (measure_iUnion_null_iff.mpr hz)
  intro g hg
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover hg)
  exact mem_iUnion.mpr ⟨i, hg, hi⟩

end Q473.CE74.FixedSheets
