import JoinStandard26
import Power27
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem power28_join [IsAffine S] [AlgebraicGeometry.IsIntegral S]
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
    (eqK : ∀ j : Fin m, Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) K) =
      (d ≫ i).ker.ideal (standard_open09 S j))
    (eqJ : ∀ j : Fin m, Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) J) =
      i.ker.ideal (standard_open09 S j))
    (surj : ∀ j : Fin m, Function.Surjective (ambientEval26 (S := S) j))
    (clear : ∀ j : Fin m, ∀ b : MvPolynomial (Fin m) Γ(S, ⊤), ∀ n : ℕ,
      b.IsHomogeneous n → ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j b) ∈
        i.ker.ideal (standard_open09 S j) → ∃ t : ℕ, MvPolynomial.X j ^ t * b ∈ J)
    (cutoff : ℕ)
    (cancel : ∀ n ≥ cutoff, ∀ b : MvPolynomial (Fin m) Γ(S, ⊤),
      b.IsHomogeneous n → linearForm26 a * b ∈ J → b ∈ J) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) :=
  by
    refine joinStandard26 d i N hN H a pivot eqs K J g gen D₀ deg hD test eqK eqJ ?_
    intro j
    rw [← linearForm26_eval a pivot j]
    exact power27_colon j (ambientEval26 (S := S) j) (surj j) J _
      (linearForm26 a) 1 (linearForm26_homogeneous a) (eqJ j) (clear j) cutoff cancel

end
end Cartier473
