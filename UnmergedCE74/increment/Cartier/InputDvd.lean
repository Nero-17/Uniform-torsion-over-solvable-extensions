import RealDvd

open AlgebraicGeometry CategoryTheory

namespace Q473Plus.Effect.Payload
open HilbertGroup Atlas RankTables RankTables.StandardChart

/-- Choose the finite test once on the ambient chart, before choosing
any smaller source chart. The same generators work on every restriction. -/
theorem noetherian_chart_dvd_input {X P : Scheme.{0}} (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    (U : P.affineOpens) [IsNoetherianRing Γ(P, U)]
    (K : Ideal Γ(P, U)) (m : ℕ)
    (s : Γ(P, U)) (hs : H.ideal U = Ideal.span {s}) :
    ∃ g : Finset Γ(P, U),
      Ideal.span (↑g : Set Γ(P, U)) = K ^ (2 * level m) ∧
      ∀ (V : X.affineOpens) (h : V.1 ≤ i ⁻¹ᵁ U.1),
        I.ideal V = Ideal.map (i.appLE U.1 V.1 h).hom K →
        (∀ x ∈ g, (i.appLE U.1 V.1 h).hom s ∣ (i.appLE U.1 V.1 h).hom x) →
        s ∈ K ^ (2 * level m) ⊔ i.ker.ideal U →
        (I ^ (2 * level m)).ideal V = (H.comap i).ideal V := by
  obtain ⟨g, hg⟩ := (K ^ (2 * level m) : Ideal Γ(P, U)).fg_of_isNoetherianRing
  refine ⟨g, hg, ?_⟩
  intro V h divisor forward backward
  exact real_chart_finite_dvd i I H U V h K m divisor s hs g hg forward backward

end Q473Plus.Effect.Payload
