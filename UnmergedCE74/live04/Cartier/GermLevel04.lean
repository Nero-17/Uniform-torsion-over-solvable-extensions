import RankUnit
import HilbertUniversalPower

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart

set_option backward.isDefEq.respectTransparency false in
theorem germLevel04 {A S : Scheme.{0}} (h : A ⟶ S) {L : Type} [Field L] (b : Spec (.of L) ⟶ S) (m : ℕ)
    [Smooth (pullback.snd h b)] {ι : Type*}
    (I H : (pullback h b).IdealSheafData) (U : ι → (pullback h b).affineOpens)
    (cover : ∀ x : ↥(pullback h b : Scheme.{0}), ∃ j, x ∈ (U j).1) 
    (eqs : ∀ j, (I.ideal (U j)) ^ (2 * level m) = H.ideal (U j))
    (s : ∀ j, Γ(pullback h b, (U j).1))
    (hs : ∀ j, H.ideal (U j) = Ideal.span {s j})
    (avoids : ∀ C ∈ irreducibleComponents ↥(pullback h b : Scheme.{0}), ¬ C ⊆ (H.support : Set ↥(pullback h b : Scheme.{0})))
    (p : ↥(pullback h b : Scheme.{0})) (V : (pullback h b).affineOpens) (hp : p ∈ V.1) :
    ∃ a : (pullback h b).presheaf.stalk p,
      Ideal.map ((pullback h b).presheaf.germ V.1 p hp).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : (pullback h b).presheaf.stalk p => a * t) ∧
      (∃ e : (pullback h b).presheaf.stalk p ≃ₗ[(pullback h b).presheaf.stalk p]
        ↥(Ideal.map ((pullback h b).presheaf.germ V.1 p hp).hom (I.ideal V)),
        ∀ t, (e t : (pullback h b).presheaf.stalk p) = a * t) ∧
      ∃ j, ∃ hj : p ∈ (U j).1, ∃! u : ((pullback h b).presheaf.stalk p)ˣ,
        ((pullback h b).presheaf.germ (U j).1 p hj).hom (s j) =
          a ^ (2 * level m) * (u : (pullback h b).presheaf.stalk p) := by
  obtain ⟨a, gen, reg, localEq⟩ := Cartier473.inputUnit (pullback.snd h b)
    I H U cover (level m) (Nat.zero_lt_of_lt (level_large m)) eqs s hs avoids p V hp
  exact ⟨a, gen, reg, Cartier473.regularIdealFrame _ a gen reg, localEq⟩

end Q473Plus.Effect.Payload
