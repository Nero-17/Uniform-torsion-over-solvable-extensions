import Join05
import Dense06

open AlgebraicGeometry

namespace Cartier473

theorem colon06 {R S : Type*} [CommRing R] [CommRing S] (q : R →+* S)
    (h : R) (reg : Function.Injective (fun t : S => q h * t)) :
    {z : R | h * z ∈ RingHom.ker q} = (RingHom.ker q : Set R) := by
  ext z
  change q (h * z) = 0 ↔ q z = 0
  rw [map_mul]
  exact ⟨fun hz => reg (hz.trans (mul_zero (q h)).symm),
    fun hz => by rw [hz, mul_zero]⟩

set_option backward.isDefEq.respectTransparency false in
theorem join_of_regular06 {X : Scheme.{0}} (I : X.IdealSheafData)
    (N : ℕ) (hN : 0 < N) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1)
    {R : ι → Type*} [∀ j, CommRing (R j)]
    (q : ∀ j, R j →+* Γ(X, (U j).1)) (surj : ∀ j, Function.Surjective (q j))
    (K : ∀ j, Ideal (R j)) (h : ∀ j, R j)
    (image : ∀ j, I.ideal (U j) = Ideal.map (q j) (K j))
    (reg : ∀ j, Function.Injective (fun t : Γ(X, (U j).1) => q j (h j) * t))
    (power : ∀ j, K j ^ (2 * N) ⊔ RingHom.ker (q j) =
      Ideal.span {h j} ⊔ RingHom.ker (q j))
    (x : X) (V : X.affineOpens) (hv : x ∈ V.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ V.1 x hv).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) :=
  join05 I N hN U cover q surj K h image
    (fun j => colon06 (q j) (h j) (reg j)) power x V hv

theorem dense_kernel_colon06 {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (H : X.IdealSheafData)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (U : X.affineOpens) {R : Type*} [CommRing R] (q : R →+* Γ(X, U.1))
    (h : R) (eq : H.ideal U = Ideal.span {q h}) :
    {z : R | h * z ∈ RingHom.ker q} = (RingHom.ker q : Set R) :=
  colon06 q h (dense06_injective H avoids U (q h) eq)

end Cartier473
