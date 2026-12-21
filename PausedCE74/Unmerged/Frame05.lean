import GermFrame04
import GermLevel04

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart

set_option backward.isDefEq.respectTransparency false in
theorem frame05 {A S : Scheme.{0}} (h : A ⟶ S) {L : Type} [Field L]
    (b : Spec (.of L) ⟶ S) (m : ℕ) [Smooth (pullback.snd h b)] {ι : Type*}
    (I H : (pullback h b).IdealSheafData) (U : ι → (pullback h b).affineOpens)
    (cover : ∀ x : ↥(pullback h b : Scheme.{0}), ∃ j, x ∈ (U j).1)
    (eqs : ∀ j, (I.ideal (U j)) ^ (2 * level m) = H.ideal (U j))
    (s : ∀ j, Γ(pullback h b, (U j).1))
    (hs : ∀ j, H.ideal (U j) = Ideal.span {s j})
    (avoids : ∀ C ∈ irreducibleComponents ↥(pullback h b : Scheme.{0}),
      ¬ C ⊆ (H.support : Set ↥(pullback h b : Scheme.{0})))
    (p : ↥(pullback h b : Scheme.{0})) (V : (pullback h b).affineOpens) (hp : p ∈ V.1) :
    ∃ e : (pullback h b).presheaf.stalk p ≃ₗ[(pullback h b).presheaf.stalk p]
        ↥(Ideal.map ((pullback h b).presheaf.germ V.1 p hp).hom (I.ideal V)),
    ∃ E : (pullback h b).presheaf.stalk p ≃ₗ[(pullback h b).presheaf.stalk p]
        ↥((Ideal.map ((pullback h b).presheaf.germ V.1 p hp).hom (I.ideal V)) ^ (2 * level m)),
      (∀ t, (E t : (pullback h b).presheaf.stalk p) =
        (e 1 : (pullback h b).presheaf.stalk p) ^ (2 * level m) * t) ∧
      ∃ j, ∃ hj : p ∈ (U j).1, ∃! u : ((pullback h b).presheaf.stalk p)ˣ,
        ((pullback h b).presheaf.germ (U j).1 p hj).hom (s j) =
          (E (u : (pullback h b).presheaf.stalk p) : (pullback h b).presheaf.stalk p) := by
  obtain ⟨a, _, _, ⟨e, he⟩, j, hj, unit⟩ :=
    germLevel04 h b m I H U cover eqs s hs avoids p V hp
  have h1 : (e 1 : (pullback h b).presheaf.stalk p) = a := by
    rw [he 1, mul_one]
  obtain ⟨E, hE, coord⟩ := Cartier473.germFrame04 _ e (level m)
    (((pullback h b).presheaf.germ (U j).1 p hj).hom (s j)) (by rw [h1]; exact unit)
  exact ⟨e, E, hE, j, hj, coord⟩

end Q473Plus.Effect.Payload
