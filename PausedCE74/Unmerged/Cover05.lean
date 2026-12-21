import GermCover04
import GermInj04
import RealDvd
import FamilyJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload

namespace Q473Plus.Effect.Payload
open HilbertGroup Atlas RankTables RankTables.StandardChart

set_option backward.isDefEq.respectTransparency false in
theorem classified_regular_cover05 {K : Type} [Field K]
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
    (∀ k (W : T.affineOpens) (h : W.1 ≤ g ⁻¹ᵁ (A k).1),
      (I ^ (2 * level m)).ideal W = (D.comap g).ideal W →
      Function.Injective (fun a : Γ(T, W.1) => (g.appLE (A k).1 W.1 h).hom (s k) * a)) →
    ∀ (x : T) (V : T.affineOpens) (hx : x ∈ V.1),
      ∃ a : T.presheaf.stalk x,
        Ideal.map (T.presheaf.germ V.1 x hx).hom (I.ideal V) = Ideal.span {a} ∧
        Function.Injective (fun t : T.presheaf.stalk x => a * t) := by
  intro T g I tests regular x V hx
  obtain ⟨k, W, hw, h, ep, eg⟩ :=
    classified_germ_cover04 H u U p families j i D A s cover eqs m I tests x V hx
  have hinj := Cartier473.germ_inj04 W ((g.appLE (A k).1 W.1 h).hom (s k))
    (regular k W h ep) x hw
  have hn : 0 < level m := Nat.zero_lt_of_lt (level_large m)
  exact HilbertGroup.cartier_of_power_local _ (2 * level m) (by omega) _ hinj eg

end Q473Plus.Effect.Payload
