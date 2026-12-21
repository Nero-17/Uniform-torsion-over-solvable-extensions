import Join09
import JoinStandard26
import Fiber26
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem joinLower90 [IsAffine S] [AlgebraicGeometry.IsIntegral S]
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
    (forward : ∀ j : Fin m, ((d ≫ i).ker.ideal (standard_open09 S j)) ^ (2 * N) ⊔
      i.ker.ideal (standard_open09 S j) ≤ Ideal.span {linear09_section a j} ⊔ i.ker.ideal (standard_open09 S j)) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) :=
by
  apply join09 (i ≫ prod.fst) d i N hN (standard_open09 S) (standard_cover09 S)
    H (linear09_section a) eqs avoids
  intro j
  refine le_antisymm (forward j) (sup_le (Ideal.span_le.mpr ?_) le_sup_right)
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  have hm := Ideal.mem_map_of_mem (ambientEval26 (S := S) j)
    (Ideal.mem_map_of_mem (dehom11 Γ(S, ⊤) j) (cert j))
  simp only [map_mul, map_pow, dehom11_pivot, one_pow, one_mul,
    linearForm26_eval a pivot j, Ideal.map_sup, Ideal.map_pow, eqK j, eqJ j] at hm
  exact hm
end
end Cartier473
