import Q473.Division.IsogenyDescent
import Q473.Division.WeilIsogeny
import Q473.Division.SimpleProjection

/-! Construction of a quasi-inverse as a morphism over an algebraically
closed field of characteristic zero. The external input has no reverse map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

/-- Nonzero morphisms between simple abelian varieties in characteristic
zero are finite étale surjections. -/
def SimpleIsogeny (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : Prop :=
  ∀ (B C : AbelianVariety k), SimpleOverClosure B → SimpleOverClosure C →
    ∀ f : GroundMap B C, f.app (CMBasePoint k) ≠ 0 →
      IsFinite (isogenyMap f).left ∧ Etale (isogenyMap f).left ∧ Surjective (isogenyMap f).left

theorem quasiInverse_of_etale {k : Type} [Field k] [IsAlgClosed k]
    {B C : AbelianVariety k} (f : GroundMap B C)
    [IsFinite (isogenyMap f).left] [Etale (isogenyMap f).left] [Surjective (isogenyMap f).left] :
    ∃ (n : ℕ) (r : GroundMap C B), 0 < n ∧ r.comp f = GroundMap.times B n := by
  obtain ⟨hs,hk⟩ := isogeny_closed_points f
  obtain ⟨r,hr⟩ := pointwise_quasi_inverse (f.app (CMBasePoint k)) hs
  let n := Nat.card (f.app (CMBasePoint k)).ker
  obtain ⟨u,hu⟩ := descend_isogeny f (GroundMap.times B n) hs r hr
  exact ⟨n,u,Nat.card_pos,hu⟩

theorem simpleQuasiInverse_of_isogeny {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (h : SimpleIsogeny k) : SimpleQuasiInverse k := by
  intro B C hB hC f hf
  obtain ⟨hi,he,hs⟩ := h B C hB hC f hf
  exact quasiInverse_of_etale f

end Q473.Division
