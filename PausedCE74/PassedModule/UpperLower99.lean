import Lower94
import UpperActual90
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem upperLower99 [IsAffine S] [AlgebraicGeometry.IsIntegral S]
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
    {k σ : Type} [CommRing k]
    (c : ∀ j : Fin m, k →+* Γ(X, (cover06 i (standard_open09 S j)).1))
    (x : ∀ j : Fin m, σ → Γ(X, (cover06 i (standard_open09 S j)).1))
    (L : Fin m → MvPolynomial σ k)
    (surj : ∀ j, Function.Surjective (MvPolynomial.eval₂Hom (c j) (x j)))
    (sat : ∀ j F, L j * F ∈ RingHom.ker (MvPolynomial.eval₂Hom (c j) (x j)) →
      F ∈ RingHom.ker (MvPolynomial.eval₂Hom (c j) (x j)))
    (eval : ∀ j, MvPolynomial.eval₂Hom (c j) (x j) (L j) =
      (i.appLE (standard_open09 S j).1 (cover06 i (standard_open09 S j)).1 le_rfl).hom
        (linear09_section a j))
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
  refine joinLower94 d i N hN H a pivot eqs K J eqK eqJ r cert c x L surj sat eval ?_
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

