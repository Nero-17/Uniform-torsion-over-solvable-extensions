import Lower27
import Fiber26
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem joinLower28 [IsAffine S] [AlgebraicGeometry.IsIntegral S]
    {D X : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [Smooth (i ≫ prod.fst)] [IsClosedImmersion d] [IsClosedImmersion i] [NoetherianSpace X]
    (N : ℕ) (hN : 0 < N) (H : (P).IdealSheafData) (a : Fin m → Γ(S, ⊤))
    (pivot : ∀ j : Fin m, linear07_coord S j j = 1)
    (eqs : ∀ j, H.ideal (standard_open09 S j) = Ideal.span {linear09_section a j})
    (K J : Ideal (MvPolynomial (Fin m) Γ(S, ⊤)))
    [DecidableEq (MvPolynomial (Fin m) Γ(S, ⊤))]
    (g : Finset (MvPolynomial (Fin m) Γ(S, ⊤)))
    (gen : Ideal.span (↑g : Set (MvPolynomial (Fin m) Γ(S, ⊤))) = K)
    (D₀ : ℕ) (deg : ∀ b ∈ g ^ (2 * N), ∃ e ≤ D₀, b.IsHomogeneous e)
    (hD : 1 ≤ D₀)
    (test : ∀ b : MvPolynomial (Fin m) Γ(S, ⊤), b.IsHomogeneous D₀ →
      (b ∈ K ^ (2 * N) ⊔ J ↔ b ∈ Ideal.span {linearForm26 a} ⊔ J))
    (eK : ∀ j : Fin m, (Γ(P, π₂ ⁻¹ᵁ coordOpen j) ⧸
      Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) K)) ≃+*
      Γ(D,(d ≫ i) ⁻¹ᵁ (standard_open09 S j).1))
    (hK : ∀ j x, eK j (Ideal.Quotient.mk
      (Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) K)) x) =
      (d ≫ i).app (standard_open09 S j).1 x)
    (eJ : ∀ j : Fin m, (Γ(P, π₂ ⁻¹ᵁ coordOpen j) ⧸
      Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) J)) ≃+*
      Γ(X,i ⁻¹ᵁ (standard_open09 S j).1))
    (hJ : ∀ j x, eJ j (Ideal.Quotient.mk
      (Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) J)) x) =
      i.app (standard_open09 S j).1 x)
    (colon : ∀ j : Fin m, {z : Γ(P, (standard_open09 S j).1) |
      (show Γ(P, (standard_open09 S j).1) from linear09_section a j) * z ∈ i.ker.ideal (standard_open09 S j)} =
      (i.ker.ideal (standard_open09 S j) : Set Γ(P, (standard_open09 S j).1))) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) :=
  joinLower27 d i N hN H a pivot eqs K J g gen D₀ deg hD test eK hK (fun j => fiber_image25 i (standard_open09 S j) (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) J) (eJ j) (hJ j)) colon
end
end Cartier473
