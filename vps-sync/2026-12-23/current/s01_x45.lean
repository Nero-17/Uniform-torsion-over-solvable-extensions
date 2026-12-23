import Q473.Fields.Assembly
import Q473.Main.Family
import Q473Plus.Exact.QuotientOrdered

namespace Q473Plus.Exact.Paper45
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

variable {g d : ℕ}

theorem tower (i : Member g d) :
    solvableLayer i.K 0 = ⊥ ∧ Monotone (solvableLayer i.K) ∧
    (∀ x : AlgebraicClosure i.K, x ∈ solvableClosure i.K ↔
      ∃ h, x ∈ solvableLayer i.K h) ∧
    i.variety.dim = g ∧ Module.finrank ℚ i.K ≤ d ∧ NoGeometricCMFactor i.variety := by
  refine ⟨?_, solvableLayer_mono i.K, mem_solvableClosure_iff i.K,
    i.dimension, i.degree, i.nonCM⟩
  have eq : (solvableLayer i.K 0).fixingSubgroup =
      (⊥ : IntermediateField i.K (AlgebraicClosure i.K)).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_bot]
    exact top_unique (derivedSeries_le_layer_fixingSubgroup i.K 0)
  rw [← InfiniteGalois.fixedField_fixingSubgroup (solvableLayer i.K 0), eq,
    InfiniteGalois.fixedField_fixingSubgroup]

theorem ordered (i : Member g d) {p : ℕ} [Fact p.Prime]
    (E : LayerCoordinates p (Fin (2 * g)) i.variety.Points)
    (h : ℕ) [Finite (PrimaryTower i.variety p h)] :
    ∃ e : Fin (2 * g) → ℕ, Monotone e ∧
      (∀ a b, a ≤ b → e b = 0 → e a = 0) ∧
      Nonempty (PrimaryTower i.variety p h ≃+ (∀ j, ZMod (p ^ e j))) := by
  obtain ⟨_, e, he, _, iso⟩ := primaryOrderedFactors i.variety E h
  refine ⟨e, he, ?_, iso⟩
  intro a b hab hb
  exact Nat.eq_zero_of_le_zero ((he hab).trans hb.le)

end Q473Plus.Exact.Paper45
