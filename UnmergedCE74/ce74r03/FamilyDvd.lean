import Cartier473Hyperplane
import HilbertUniversalPower

open AlgebraicGeometry CategoryTheory

namespace Q473Plus.Effect.Payload
open HilbertGroup Atlas RankTables RankTables.StandardChart

theorem family_chart_mem_iff_dvd {P : Scheme.{0}} (H : P.IdealSheafData)
    (U : P.affineOpens) (s : Γ(P, U)) (hs : H.ideal U = Ideal.span {s})
    (x : Γ(P, U)) : x ∈ H.ideal U ↔ s ∣ x := by
  rw [hs, Ideal.mem_span_singleton]

/-- Test the actual power on a source chart using its finite generators
and the restriction of the ambient equation. -/
theorem family_level_chart_iff_dvd {X P : Scheme.{0}} (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (V : P.affineOpens) (U : X.affineOpens) (h : U.1 ≤ i ⁻¹ᵁ V.1)
    (s : Γ(P, V)) (hs : H.ideal V = Ideal.span {s}) (m : ℕ)
    (g : Finset Γ(X, U))
    (hg : Ideal.span (↑g : Set Γ(X, U)) = (I ^ (2 * level m)).ideal U) :
    (I ^ (2 * level m)).ideal U = (H.comap i).ideal U ↔
      (∀ x ∈ g, (i.appLE V.1 U.1 h).hom s ∣ x) ∧
      (i.appLE V.1 U.1 h).hom s ∈ (I ^ (2 * level m)).ideal U := by
  have eqn := H.cartier473_pull_span i V U h s hs
  constructor
  · intro e
    constructor
    · intro x hx
      apply (family_chart_mem_iff_dvd (H.comap i) U _ eqn x).mp
      rw [← e, ← hg]
      exact Ideal.subset_span hx
    · rw [e, eqn]
      exact Ideal.subset_span (Set.mem_singleton _)
  · rintro ⟨a, b⟩
    apply le_antisymm
    · rw [← hg]
      exact Ideal.span_le.mpr (fun x hx =>
        (family_chart_mem_iff_dvd (H.comap i) U _ eqn x).mpr (a x hx))
    · rw [eqn]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr b)

end Q473Plus.Effect.Payload

