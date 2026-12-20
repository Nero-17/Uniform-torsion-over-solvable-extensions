import FamilyQuotient
import FamilyDvd

open AlgebraicGeometry CategoryTheory

namespace Q473Plus.Effect.Payload
open HilbertGroup Atlas RankTables RankTables.StandardChart

/-- The finite source list is obtained by restricting ambient power generators.
The reverse membership can be checked modulo the defining equations. -/
theorem real_chart_finite_dvd {X P : Scheme.{0}} (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (U : P.affineOpens) (V : X.affineOpens) (h : V.1 ≤ i ⁻¹ᵁ U.1)
    (K : Ideal Γ(P, U)) (m : ℕ)
    (divisor : I.ideal V = Ideal.map (i.appLE U.1 V.1 h).hom K)
    (s : Γ(P, U)) (hs : H.ideal U = Ideal.span {s})
    (g : Finset Γ(P, U))
    (hg : Ideal.span (↑g : Set Γ(P, U)) = K ^ (2 * level m))
    (forward : ∀ x ∈ g, (i.appLE U.1 V.1 h).hom s ∣ (i.appLE U.1 V.1 h).hom x)
    (backward : s ∈ K ^ (2 * level m) ⊔ i.ker.ideal U) :
    (I ^ (2 * level m)).ideal V = (H.comap i).ideal V := by
  classical
  let q := (i.appLE U.1 V.1 h).hom
  have power : (I ^ (2 * level m)).ideal V = Ideal.map q (K ^ (2 * level m)) := by
    change (I.ideal V) ^ (2 * level m) = _
    rw [divisor, Ideal.map_pow]
  have gens : Ideal.span (↑(g.image q) : Set Γ(X, V)) =
      (I ^ (2 * level m)).ideal V := by
    rw [power, ← hg, Ideal.map_span, Finset.coe_image]
  apply (family_level_chart_iff_dvd i I H U V h s hs m (g.image q) gens).mpr
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact forward x hx
  · rw [power]
    have incl : K ^ (2 * level m) ⊔ i.ker.ideal U ≤
        Ideal.comap q (Ideal.map q (K ^ (2 * level m))) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mp le_rfl) ?_
      intro x hx
      change q x ∈ Ideal.map q (K ^ (2 * level m))
      have zero : q x = 0 := Cartier473.family_chart_ker i U V h hx
      rw [zero]
      exact Ideal.zero_mem _
    exact incl backward

end Q473Plus.Effect.Payload
