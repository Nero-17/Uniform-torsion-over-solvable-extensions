import GermJoin04
import FamilyUnit
import HilbertUniversalPower

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart

set_option backward.isDefEq.respectTransparency false in
theorem markedLevelGerm05 {A S D : Scheme.{0}} (h : A ⟶ S)
    {L : Type} [Field L] (b : Spec (.of L) ⟶ S) (m : ℕ)
    (d : D ⟶ pullback h b) [IsClosedImmersion d]
    (U : (pullback h b).affineOpens)
    {R : Type*} [CommRing R] (J : Ideal R) (s : R)
    (e : (R ⧸ J) ≃+* Γ(pullback h b, U.1))
    (hc : {r : R | s * r ∈ J} = (J : Set R))
    (hp : (d.ker ^ (2 * level m)).ideal U = Ideal.span {e (Ideal.Quotient.mk J s)})
    (x : ↥(pullback h b : Scheme.{0})) (hx : x ∈ U.1)
    (V : (pullback h b).affineOpens) (hv : x ∈ V.1) :
    ∃ a : (pullback h b).presheaf.stalk x,
      Ideal.map ((pullback h b).presheaf.germ V.1 x hv).hom (d.ker.ideal V) =
        Ideal.span {a} ∧
      Function.Injective (fun t : (pullback h b).presheaf.stalk x => a * t) ∧
      ∃! u : ((pullback h b).presheaf.stalk x)ˣ,
        ((pullback h b).presheaf.germ U.1 x hx).hom (e (Ideal.Quotient.mk J s)) =
          a ^ (2 * level m) * (u : (pullback h b).presheaf.stalk x) := by
  obtain ⟨a, gen, reg⟩ := Cartier473.germ_join04 d.ker (level m)
    (Nat.zero_lt_of_lt (level_large m)) U J s e hc hp x hx V hv
  refine ⟨a, gen, reg, Cartier473.familyUnit _ a _ (level m) gen reg ?_⟩
  exact d.ker.cartier473_germ_pow_span (U := U) (V := V) hx hv (2 * level m) _ hp

end Q473Plus.Effect.Payload
