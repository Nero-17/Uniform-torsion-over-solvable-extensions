import Join06
import HilbertUniversalPower

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart

set_option backward.isDefEq.respectTransparency false in
theorem relativeLevel09 {A S T D P : Scheme.{0}} (f : A ⟶ S)
    {L : Type} [Field L] (r : T ⟶ S) (b : Spec (.of L) ⟶ T) (m : ℕ)
    [Smooth (pullback.snd f (b ≫ r))]
    (d : D ⟶ pullback f (b ≫ r)) (i : pullback f (b ≫ r) ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (V : Fin ((2 * level m) ^ (4 * m)) → P.affineOpens)
    (cover : ∀ y : P, ∃ j, y ∈ (V j).1)
    (H : P.IdealSheafData) (h : ∀ j, Γ(P, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (avoids : ∀ C ∈ irreducibleComponents ↥(pullback f (b ≫ r) : Scheme.{0}), ¬ C ⊆ ((H.comap i).support : Set ↥(pullback f (b ≫ r) : Scheme.{0})))
    (power : d.ker ^ (2 * level m) = H.comap i)
    (x : ↥(pullback f (b ≫ r) : Scheme.{0})) (W : (pullback f (b ≫ r)).affineOpens) (hw : x ∈ W.1) :
    ∃ a : (pullback f (b ≫ r)).presheaf.stalk x,
      Ideal.map ((pullback f (b ≫ r)).presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
      Function.Injective (fun t : (pullback f (b ≫ r)).presheaf.stalk x => a * t) := by
  exact Cartier473.join06 (pullback.snd f (b ≫ r)) d i (level m)
    (Nat.zero_lt_of_lt (level_large m)) V cover H h eqs avoids power x W hw

end Q473Plus.Effect.Payload
