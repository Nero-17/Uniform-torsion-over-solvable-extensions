import FamilyCover
import RealDvd
import FamilyJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload

namespace Q473Plus.Effect.Payload
open HilbertGroup Atlas RankTables RankTables.StandardChart

set_option backward.isDefEq.respectTransparency false in
theorem classified_germ_cover04 {K : Type} [Field K]
    {X E Y P : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ j, H.Family (U.f j ≫ p)) (j : U.I₀)
    (i : E ⟶ P) (D : P.IdealSheafData) {ι : Type*}
    (A : ι → P.affineOpens) (s : ∀ k, Γ(P, (A k).1))
    (cover : ∀ y : P, ∃ k, y ∈ (A k).1)
    (eqs : ∀ k, D.ideal (A k) = Ideal.span {s k}) (m : ℕ) :
    let T := pullback u (H.maps U p families j)
    let g := pullback.fst u (H.maps U p families j) ≫ i
    ∀ I : T.IdealSheafData,
    (∀ k, ∃ J : Ideal Γ(P, (A k).1), ∃ b : Finset Γ(P, (A k).1),
      Ideal.span (↑b : Set Γ(P, (A k).1)) = J ^ (2 * level m) ∧
      s k ∈ J ^ (2 * level m) ⊔ g.ker.ideal (A k) ∧
      ∀ (W : T.affineOpens) (h : W.1 ≤ g ⁻¹ᵁ (A k).1),
        I.ideal W = Ideal.map (g.appLE (A k).1 W.1 h).hom J ∧
        ∀ t ∈ b, (g.appLE (A k).1 W.1 h).hom (s k) ∣
          (g.appLE (A k).1 W.1 h).hom t) →
    ∀ (x : T) (V : T.affineOpens) (hx : x ∈ V.1),
      ∃ k, ∃ W : T.affineOpens, ∃ hw : x ∈ W.1, ∃ h : W.1 ≤ g ⁻¹ᵁ (A k).1,
        (I ^ (2 * level m)).ideal W = (D.comap g).ideal W ∧
        (Ideal.map (T.presheaf.germ V.1 x hx).hom (I.ideal V)) ^ (2 * level m) =
          Ideal.span (Singleton.singleton ((T.presheaf.germ W.1 x hw).hom
            ((g.appLE (A k).1 W.1 h).hom (s k)))) := by
  intro T g I tests x V hx
  obtain ⟨k, hk⟩ := cover (g x)
  obtain ⟨_, ⟨W, hW, rfl⟩, hy, hsub⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (g ⁻¹ᵁ (A k).1 : T.Opens) from hk) (g ⁻¹ᵁ (A k).1).isOpen
  obtain ⟨J, b, hb, hmem, restrict⟩ := tests k
  obtain ⟨hdiv, hdvd⟩ := restrict ⟨W, hW⟩ hsub
  have ep := real_chart_finite_dvd g I D (A k) ⟨W, hW⟩ hsub J m hdiv
    (s k) (eqs k) b hb hdvd hmem
  refine ⟨k, ⟨W, hW⟩, hy, hsub, ep, ?_⟩
  exact I.cartier473_germ_pow_span (U := ⟨W, hW⟩) (V := V) hy hx (2 * level m) _
    (ep.trans (D.cartier473_pull_span g (A k) ⟨W, hW⟩ hsub (s k) (eqs k)))

end Q473Plus.Effect.Payload

