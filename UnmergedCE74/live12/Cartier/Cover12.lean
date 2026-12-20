import Cover09
import Join09

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload

namespace Cartier473

variable {S X D : Scheme.{0}} [IsAffine S] {I : Type}

theorem fixed_cover12 (i : X ⟶ S ⨯ projective I) [IsClosedImmersion i] :
    (∀ x : X, ∃ j : I, x ∈ (cover06 i (standard_open09 S j)).1) ∧
    (∀ j : I, Function.Surjective (i.app (standard_open09 S j).1).hom) :=
  ⟨cover06_covers i (standard_open09 S) (standard_cover09 S),
    fun j => cover06_surjective i (standard_open09 S j)⟩

set_option backward.isDefEq.respectTransparency false in
theorem standard_join12 [AlgebraicGeometry.IsIntegral S]
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective I)
    [IsClosedImmersion d] [IsClosedImmersion i] [Smooth (i ≫ prod.fst)]
    (N : ℕ) (hN : 0 < N) (H : (S ⨯ projective I).IdealSheafData)
    (h : ∀ j : I, Γ(S ⨯ projective I, (standard_open09 S j).1))
    (eqs : ∀ j, H.ideal (standard_open09 S j) = Ideal.span {h j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (tests : ∀ j : I, ((d ≫ i).ker.ideal (standard_open09 S j)) ^ (2 * N) ⊔
      i.ker.ideal (standard_open09 S j) =
      Ideal.span {h j} ⊔ i.ker.ideal (standard_open09 S j)) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ a : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {a} ∧
        Function.Injective (fun t : X.presheaf.stalk x => a * t) :=
  join09 (i ≫ prod.fst) d i N hN (standard_open09 S) (standard_cover09 S)
    H h eqs avoids tests

end Cartier473
