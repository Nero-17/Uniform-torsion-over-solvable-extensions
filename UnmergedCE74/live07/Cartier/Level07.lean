import Frame05
import GermLevel04

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart

set_option backward.isDefEq.respectTransparency false in
theorem relativeLevel07 {A S T : Scheme.{0}} (h : A ⟶ S) {L : Type} [Field L]
    (r : T ⟶ S) (b : Spec (.of L) ⟶ T) (m : ℕ) [Smooth (pullback.snd h (b ≫ r))] {ι : Type*}
    (I H : A.IdealSheafData) (U : ι → (pullback h (b ≫ r)).affineOpens)
    (cover : ∀ x : ↥(pullback h (b ≫ r) : Scheme.{0}), ∃ j, x ∈ (U j).1)
    (eqs : ∀ j, ((I.comap (pullback.fst h (b ≫ r))).ideal (U j)) ^ (2 * level m) = (H.comap (pullback.fst h (b ≫ r))).ideal (U j))
    (s : ∀ j, Γ(pullback h (b ≫ r), (U j).1))
    (hs : ∀ j, (H.comap (pullback.fst h (b ≫ r))).ideal (U j) = Ideal.span {s j})
    (avoids : ∀ C ∈ irreducibleComponents ↥(pullback h (b ≫ r) : Scheme.{0}),
      ¬ C ⊆ ((H.comap (pullback.fst h (b ≫ r))).support : Set ↥(pullback h (b ≫ r) : Scheme.{0})))
    (p : ↥(pullback h (b ≫ r) : Scheme.{0})) (V : (pullback h (b ≫ r)).affineOpens) (hp : p ∈ V.1) :
    ∃ e : (pullback h (b ≫ r)).presheaf.stalk p ≃ₗ[(pullback h (b ≫ r)).presheaf.stalk p]
        ↥(Ideal.map ((pullback h (b ≫ r)).presheaf.germ V.1 p hp).hom ((I.comap (pullback.fst h (b ≫ r))).ideal V)),
    ∃ E : (pullback h (b ≫ r)).presheaf.stalk p ≃ₗ[(pullback h (b ≫ r)).presheaf.stalk p]
        ↥((Ideal.map ((pullback h (b ≫ r)).presheaf.germ V.1 p hp).hom ((I.comap (pullback.fst h (b ≫ r))).ideal V)) ^ (2 * level m)),
      (∀ t, (E t : (pullback h (b ≫ r)).presheaf.stalk p) =
        (e 1 : (pullback h (b ≫ r)).presheaf.stalk p) ^ (2 * level m) * t) ∧
      ∃ j, ∃ hj : p ∈ (U j).1, ∃! u : ((pullback h (b ≫ r)).presheaf.stalk p)ˣ,
        ((pullback h (b ≫ r)).presheaf.germ (U j).1 p hj).hom (s j) =
          (E (u : (pullback h (b ≫ r)).presheaf.stalk p) : (pullback h (b ≫ r)).presheaf.stalk p) := by
  exact frame05 h (b ≫ r) m (I.comap (pullback.fst h (b ≫ r)))
    (H.comap (pullback.fst h (b ≫ r))) U cover eqs s hs avoids p V hp

end Q473Plus.Effect.Payload
