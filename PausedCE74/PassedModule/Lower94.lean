import Lower90
import ColonEvalRegular90
import Colon12
import Colon06
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem joinLower94 [IsAffine S] [AlgebraicGeometry.IsIntegral S]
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
    (forward : ∀ j : Fin m, ((d ≫ i).ker.ideal (standard_open09 S j)) ^ (2 * N) ⊔
      i.ker.ideal (standard_open09 S j) ≤ Ideal.span {linear09_section a j} ⊔ i.ker.ideal (standard_open09 S j)) :
    d.ker ^ (2 * N) = H.comap i ∧
    ∀ (x : X) (W : X.affineOpens) (hw : x ∈ W.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ W.1 x hw).hom (d.ker.ideal W) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) :=
 by
  let V : Fin m → (P).affineOpens := standard_open09 S
  let U := fun j => cover06 i (V j)
  let q := fun j => (i.appLE (V j).1 (U j).1 le_rfl).hom
  let h : ∀ j, Γ(P, (V j).1) := linear09_section a
  have hc : ∀ j, {z : Γ(P, (V j).1) | h j * z ∈ RingHom.ker (q j)} =
      (RingHom.ker (q j) : Set Γ(P, (V j).1)) := by
    intro j
    apply colon06
    have reg := colon_eval_regular90 (c j) (x j) (L j) (surj j) (sat j) 1
    rw [eval j] at reg
    intro b b' e
    change q j (h j) * b = q j (h j) * b' at e
    apply reg
    change (q j (h j)) ^ (2 * 1) * b = (q j (h j)) ^ (2 * 1) * b'
    simpa only [Nat.mul_one, pow_two, mul_assoc] using
      congrArg (fun t => q j (h j) * t) e
  have avoids := colon_avoids12 (H.comap i) U (cover06_covers i V (standard_cover09 S)) q
    (fun j => closed_appLE_surjective i (V j)) h
    (fun j => H.cartier473_pull_span i (V j) (U j) le_rfl (h j) (eqs j)) hc
  exact joinLower90 d i N hN H a pivot eqs K J eqK eqJ r cert avoids forward
end
end Cartier473
