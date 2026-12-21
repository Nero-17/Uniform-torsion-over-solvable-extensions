import ResidueCartier158
import RankUnit
import StalkFamily158
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorFrame158 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    (∀ C ∈ irreducibleComponents X, ∃ x ∈ C, ∃ j, ∃ hx : x ∈ (U j).1,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        ((X.presheaf.germ (U j).1 x hx).hom (chart_eval24 i j H)) ≠ 0) →
    ∀ (x : X) (V : X.affineOpens) (hx : x ∈ V.1),
      let J := Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V)
      ∃ e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] J,
        ∀ j, ∀ hj : x ∈ (U j).1, ∃! u : (X.presheaf.stalk x)ˣ,
          (e 1 : X.presheaf.stalk x) ^ (2*N) = (u : X.presheaf.stalk x) *
            (X.presheaf.germ (U j).1 x hj).hom (chart_eval24 i j H) := by
  intro U H power witness x V hx J
  obtain ⟨b,gen,reg⟩ := residueCartier158 d i f N hN F a power witness x V hx
  obtain ⟨e,he⟩ := regularIdealFrame J b gen reg
  refine ⟨e, ?_⟩
  intro j hj
  rw [he 1, mul_one]
  have hp := d.ker.cartier473_germ_pow_span (U := U j) (V := V) hj hx (2*N)
    (chart_eval24 i j H) (power j)
  rw [gen, Ideal.span_singleton_pow] at hp
  apply overlapUnit146 hp
  suffices h : ∀ n : ℕ, Function.Injective (fun t : X.presheaf.stalk x => b ^ n * t) from h _
  intro n
  induction n with
  | zero => simpa using (Function.injective_id : Function.Injective (id : X.presheaf.stalk x → _))
  | succ n ih =>
    intro y z eq
    apply ih
    apply reg
    simpa only [pow_succ', mul_assoc] using eq
end Cartier473
