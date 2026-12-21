import Join05
import RankUnit

open AlgebraicGeometry

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem frame06 {X : Scheme.{0}} (I : X.IdealSheafData)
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
    ∃ e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
        ↥(Ideal.map (X.presheaf.germ V.1 x hv).hom (I.ideal V)),
      ∀ t, (e t : X.presheaf.stalk x) = (e 1 : X.presheaf.stalk x) * t := by
  obtain ⟨a, gen, reg⟩ := join05 I N hN U cover q surj K h image colon power x V hv
  obtain ⟨e, he⟩ := regularIdealFrame _ a gen reg
  refine ⟨e, ?_⟩
  intro t
  rw [he t, he 1, mul_one]

end Cartier473
