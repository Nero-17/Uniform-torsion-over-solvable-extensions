import FamilyCover
import InputDvd
import FamilyJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload

namespace Q473Plus.Effect.Payload
open HilbertGroup Atlas RankTables RankTables.StandardChart

set_option backward.isDefEq.respectTransparency false in
theorem classified_noetherian_cartier {K : Type} [Field K]
    {X E Y P : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ j, H.Family (U.f j ≫ p)) (j : U.I₀)
    [Smooth (pullback.snd u (H.maps U p families j))]
    [AlgebraicGeometry.IsIntegral (U.X j)]
    (i : E ⟶ P) (D : P.IdealSheafData) {ι : Type*}
    (A : ι → P.affineOpens) (s : ∀ k, Γ(P, (A k).1))
    [∀ k, IsNoetherianRing Γ(P, (A k).1)]
    (cover : ∀ y : P, ∃ k, y ∈ (A k).1)
    (eqs : ∀ k, D.ideal (A k) = Ideal.span {s k}) (m : ℕ) :
    let T := pullback u (H.maps U p families j)
    let g := pullback.fst u (H.maps U p families j) ≫ i
    ∀ I : T.IdealSheafData,
    (∀ C ∈ irreducibleComponents T, ¬ C ⊆ ((D.comap g).support : Set T)) →
    (∀ k, ∃ J : Ideal Γ(P, (A k).1),
      J ^ (2 * level m) ≤ Ideal.span {s k} ⊔ g.ker.ideal (A k) ∧
      s k ∈ J ^ (2 * level m) ⊔ g.ker.ideal (A k) ∧
      ∀ (W : T.affineOpens) (h : W.1 ≤ g ⁻¹ᵁ (A k).1),
        I.ideal W = Ideal.map (g.appLE (A k).1 W.1 h).hom J) →
    ∀ (x : T) (V : T.affineOpens) (hx : x ∈ V.1),
      ∃ a : T.presheaf.stalk x,
        Ideal.map (T.presheaf.germ V.1 x hx).hom (I.ideal V) = Ideal.span {a} ∧
        Function.Injective (fun t : T.presheaf.stalk x => a * t) := by
  intro T g I avoids tests x V hx
  refine Cartier473.pullback_cartier_chartwise
    (pullback.snd u (H.maps U p families j)) g I D (level m)
    (Nat.zero_lt_of_lt (level_large m)) avoids ?_ x V hx
  intro y
  obtain ⟨k, hk⟩ := cover (g y)
  obtain ⟨_, ⟨W, hW, rfl⟩, hy, hsub⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open
      (show y ∈ (g ⁻¹ᵁ (A k).1 : T.Opens) from hk) (g ⁻¹ᵁ (A k).1).isOpen
  obtain ⟨J, incl, back, restrict⟩ := tests k
  obtain ⟨b, hb, check⟩ := noetherian_chart_dvd_input g I D (A k) J m (s k) (eqs k)
  refine ⟨A k, ⟨W, hW⟩, hy, hsub, check ⟨W, hW⟩ hsub
    (restrict ⟨W, hW⟩ hsub) ?_ back, s k, family_chart_mem_iff_dvd D (A k) (s k) (eqs k)⟩
  intro t ht
  have htJ : t ∈ J ^ (2 * level m) := by
    rw [← hb]
    exact Ideal.subset_span ht
  obtain ⟨a, ha, c, hc, e⟩ := Submodule.mem_sup.mp (incl htJ)
  have hc0 : (g.appLE (A k).1 W hsub).hom c = 0 :=
    Cartier473.family_chart_ker g (A k) ⟨W, hW⟩ hsub hc
  rw [← e, map_add, hc0, add_zero]
  exact map_dvd (g.appLE (A k).1 W hsub).hom (Ideal.mem_span_singleton.mp ha)

end Q473Plus.Effect.Payload
