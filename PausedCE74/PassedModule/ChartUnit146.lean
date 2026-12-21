import UnitOverlap146
import StandardRefinement142
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem chartSpan146 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion i]
    (N : ℕ) (j : ι) (H : MvPolynomial ι Γ(S,⊤))
    (W : X.affineOpens) (h : W ≤ cover06 i (standard_open09 S j))
    (eq : (d.ker.ideal (cover06 i (standard_open09 S j))) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set _)) :
    Ideal.span ({chart_restrict26 i j W.1 h H} : Set Γ(X,W.1)) =
      (d.ker.ideal W) ^ (2*N) := by
  let r := (X.presheaf.map (homOfLE (show W.1 ≤ (cover06 i (standard_open09 S j)).1 from h)).op).hom
  have e := congrArg (Ideal.map r) eq
  have he : Ideal.map r (d.ker.ideal (cover06 i (standard_open09 S j))) = d.ker.ideal W :=
    d.ker.map_ideal h
  rw [Ideal.map_pow, he, Ideal.map_span, Set.image_singleton] at e
  exact e.symm

set_option backward.isDefEq.respectTransparency false in
theorem chartUnit146 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion i]
    (N : ℕ) (j k : ι) (H : MvPolynomial ι Γ(S,⊤))
    (W : X.affineOpens) (hj : W ≤ cover06 i (standard_open09 S j))
    (hk : W ≤ cover06 i (standard_open09 S k))
    (eq : ∀ l, (d.ker.ideal (cover06 i (standard_open09 S l))) ^ (2*N) =
      Ideal.span ({chart_eval24 i l H} : Set _))
    (reg : Function.Injective (fun x : Γ(X,W.1) => chart_restrict26 i j W.1 hj H * x)) :
    ∃! u : Γ(X,W.1)ˣ, chart_restrict26 i j W.1 hj H =
      (u : Γ(X,W.1)) * chart_restrict26 i k W.1 hk H :=
  overlapUnit146 ((chartSpan146 d i N j H W hj (eq j)).trans
    (chartSpan146 d i N k H W hk (eq k)).symm) reg
end Cartier473
