import Local05
import GermJoin04
import ChartQuotient

open AlgebraicGeometry

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem join05 {X : Scheme.{0}} (I : X.IdealSheafData)
    (N : ℕ) (hN : 0 < N) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1)
    {R : ι → Type*} [∀ j, CommRing (R j)]
    (q : ∀ j, R j →+* Γ(X, (U j).1)) (surj : ∀ j, Function.Surjective (q j))
    (K : ∀ j, Ideal (R j)) (h : ∀ j, R j)
    (image : ∀ j, I.ideal (U j) = Ideal.map (q j) (K j))
    (colon : ∀ j, {z : R j | h j * z ∈ RingHom.ker (q j)} =
      (RingHom.ker (q j) : Set (R j)))
    (power : ∀ j, K j ^ (2 * N) ⊔ RingHom.ker (q j) =
      Ideal.span {h j} ⊔ RingHom.ker (q j))
    (x : X) (V : X.affineOpens) (hv : x ∈ V.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ V.1 x hv).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  obtain ⟨j, hx⟩ := cover x
  have heq : (I ^ (2 * N)).ideal (U j) = Ideal.span {q j (h j)} := by
    change (I.ideal (U j)) ^ (2 * N) = _
    rw [image j, chart_power_of_ambient_sup (q j) _ _ _ _ le_rfl (power j),
      Ideal.map_span, Set.image_singleton]
  apply Q473Plus.Effect.Payload.HilbertGroup.cartier_of_power_local _
    (2 * N) (by omega) (X.presheaf.germ (U j).1 x hx (q j (h j)))
  · exact germ_inj04 (U j) _ (local05 (q j) (surj j) (h j) (colon j)) x hx
  · exact I.cartier473_germ_pow_span (U := U j) (V := V) hx hv (2 * N) _ heq

end Cartier473
