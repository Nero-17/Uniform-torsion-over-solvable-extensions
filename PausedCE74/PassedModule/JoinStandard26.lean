import JoinDegree24
import Linear09
import Cover09

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

def ambientCoeff26 (j : Fin m) : Γ(S, ⊤) →+* Γ(P, π₂ ⁻¹ᵁ coordOpen j) :=
  (((P).presheaf.map (homOfLE (show π₂ ⁻¹ᵁ coordOpen j ≤ ⊤ from le_top)).op).hom).comp
    (prod.fst : P ⟶ S).appTop.hom

def ambientEval26 (j : Fin m) :
    MvPolynomial {r : Fin m // r ≠ j} Γ(S, ⊤) →+* Γ(P, π₂ ⁻¹ᵁ coordOpen j) :=
  MvPolynomial.eval₂Hom (ambientCoeff26 (S := S) j) (fun k => linear07_coord S j k.val)

def linearForm26 (a : Fin m → Γ(S, ⊤)) : MvPolynomial (Fin m) Γ(S, ⊤) :=
  ∑ k, MvPolynomial.C (a k) * MvPolynomial.X k

theorem linearForm26_homogeneous (a : Fin m → Γ(S, ⊤)) :
    (linearForm26 a).IsHomogeneous 1 := by
  change linearForm26 a ∈ MvPolynomial.homogeneousSubmodule (Fin m) Γ(S, ⊤) 1
  unfold linearForm26
  apply Submodule.sum_mem
  intro j _
  have hc : (MvPolynomial.C (a j) : MvPolynomial (Fin m) Γ(S, ⊤)).IsHomogeneous 0 := by
    apply MvPolynomial.isHomogeneous_C
  have hx : (MvPolynomial.X j : MvPolynomial (Fin m) Γ(S, ⊤)).IsHomogeneous 1 := by
    apply MvPolynomial.isHomogeneous_X
  change (MvPolynomial.C (a j) * (MvPolynomial.X j : MvPolynomial (Fin m) Γ(S, ⊤))).IsHomogeneous 1
  simpa only [zero_add] using hc.mul hx

theorem linearForm26_eval (a : Fin m → Γ(S, ⊤))
    (pivot : ∀ j : Fin m, linear07_coord S j j = 1) (j : Fin m) :
    ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j (linearForm26 a)) = linear09_section a j := by
  unfold linearForm26 linear09_section
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul]
  congr 1
  · simp [dehom11, ambientEval26, ambientCoeff26, linear09_coeff]
  · by_cases hk : k = j
    · subst k
      rw [dehom11_pivot, map_one, pivot]
    · rw [dehom11_other j k hk]
      simp [ambientEval26]

set_option backward.isDefEq.respectTransparency false in
theorem joinStandard26 [IsAffine S] [AlgebraicGeometry.IsIntegral S]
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
    (colon : ∀ j : Fin m, {z : Γ(P, (standard_open09 S j).1) |
      (show Γ(P, (standard_open09 S j).1) from linear09_section a j) * z ∈ i.ker.ideal (standard_open09 S j)} =
      (i.ker.ideal (standard_open09 S j) : Set Γ(P, (standard_open09 S j).1))) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) :=
  joinDegree24 (i ≫ prod.fst) d i N hN (standard_open09 S) (standard_cover09 S)
    H (linear09_section a) eqs K J (linearForm26 a) g gen D₀ deg (linearForm26_homogeneous a)
    hD test (ambientEval26 (S := S)) eqK eqJ (linearForm26_eval a pivot) colon

end
end Cartier473

