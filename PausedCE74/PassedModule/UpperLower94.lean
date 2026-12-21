import Lower90
import UpperActual90
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem upperLower94 [IsAffine S] [AlgebraicGeometry.IsIntegral S]
    {D X : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [Smooth (i ≫ prod.fst)] [IsClosedImmersion d] [IsClosedImmersion i] [NoetherianSpace X]
    (N : ℕ) (hN : 0 < N) (H : (P).IdealSheafData) (a : Fin m → Γ(S, ⊤))
    (pivot : ∀ j : Fin m, linear07_coord S j j = 1)
    (eqs : ∀ j, H.ideal (standard_open09 S j) = Ideal.span {linear09_section a j})
    (K J : Ideal (MvPolynomial (Fin m) Γ(S, ⊤)))
    (eqK : ∀ j : Fin m, Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) K) =
      (d ≫ i).ker.ideal (standard_open09 S j))
    (eqJ : ∀ j : Fin m, Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) J) =
      i.ker.ideal (standard_open09 S j))
    (r : Fin m → ℕ)
    (cert : ∀ j : Fin m, MvPolynomial.X j ^ r j * linearForm26 a ∈ K ^ (2 * N) ⊔ J)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    [DecidableEq (MvPolynomial (Fin m) Γ(S, ⊤))]
    (g : Finset (MvPolynomial (Fin m) Γ(S, ⊤))) (D₀ : ℕ)
    (gen : Ideal.span (↑g : Set (MvPolynomial (Fin m) Γ(S, ⊤))) = K)
    (deg : ∀ a ∈ g ^ (2 * N), ∃ n ≤ D₀, a.IsHomogeneous n)
    (test : ∀ p : MvPolynomial (Fin m) Γ(S, ⊤), p.IsHomogeneous D₀ →
      p ∈ K ^ (2 * N) → p ∈ Ideal.span {linearForm26 a} ⊔ J) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) :=
by
  refine joinLower90 d i N hN H a pivot eqs K J eqK eqJ r cert avoids ?_
  have hj : ∀ j : Fin m, Ideal.map (ambientEval26 (S := S) j)
      (Ideal.map (dehom11 Γ(S, ⊤) j) J) = RingHom.ker (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom :=
    fun j => (eqJ j).trans (i.ker_apply (standard_open09 S j))
  intro j
  have hu := upperActual90 d i (fun t => (standard_open09 S t).2) K J
    (linearForm26 a) g N D₀ gen deg test hj eqK j
  rw [linearForm26_eval a pivot j] at hu
  rw [i.ker_apply (standard_open09 S j)]
  exact hu
end
end Cartier473
