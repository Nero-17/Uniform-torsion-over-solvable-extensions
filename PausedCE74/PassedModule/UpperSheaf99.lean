import UpperLower99
import UpperActual90
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem upperSheaf99 [IsAffine S] [AlgebraicGeometry.IsIntegral S]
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
    ∀ t : ℕ, d.ker ^ (2 * N * t) = (H.comap i) ^ t := by
  have he := (upperLower99 d i N hN H a pivot eqs K J eqK eqJ r cert
    c x L surj sat eval g D₀ gen deg test).1
  intro t
  rw [pow_mul, he]
end
end Cartier473
