import Colon06
import Inj05
import GermDense04

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem colon_restrict_stalk12 {X : Scheme.{0}} (U V : X.affineOpens)
    (i : V.1 ⟶ U.1) {R : Type*} [CommRing R] (q : R →+* Γ(X, U.1))
    (surj : Function.Surjective q) (h : R)
    (hc : {z : R | h * z ∈ RingHom.ker q} = (RingHom.ker q : Set R))
    (x : X) (hx : x ∈ V.1) :
    Function.Injective (fun t : X.presheaf.stalk x =>
      X.presheaf.germ V.1 x hx (X.presheaf.map i.op (q h)) * t) := by
  rw [X.presheaf.germ_res_apply]
  exact germ_inj04 U (q h) (local05 q surj h hc) x (leOfHom i hx)

set_option backward.isDefEq.respectTransparency false in
theorem colon_restrict12 {X : Scheme.{0}} (U V : X.affineOpens)
    (i : V.1 ⟶ U.1) {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* Γ(X, U.1)) (surj : Function.Surjective q) (h : R)
    (hc : {z : R | h * z ∈ RingHom.ker q} = (RingHom.ker q : Set R))
    (r : S →+* Γ(X, V.1)) (k : S) (eq : r k = X.presheaf.map i.op (q h)) :
    {z : S | k * z ∈ RingHom.ker r} = (RingHom.ker r : Set S) := by
  apply colon06
  rw [eq]
  exact inj05 V.1 _ (colon_restrict_stalk12 U V i q surj h hc)

theorem colon_avoids12 {X : Scheme.{0}} [NoetherianSpace X]
    (H : X.IdealSheafData) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1)
    {R : ι → Type*} [∀ j, CommRing (R j)]
    (q : ∀ j, R j →+* Γ(X, (U j).1)) (surj : ∀ j, Function.Surjective (q j))
    (h : ∀ j, R j) (eq : ∀ j, H.ideal (U j) = Ideal.span {q j (h j)})
    (hc : ∀ j, {z : R j | h j * z ∈ RingHom.ker (q j)} =
      (RingHom.ker (q j) : Set (R j))) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) :=
  germ_dense04_avoids H U cover fun j =>
    ⟨q j (h j), eq j, local05 (q j) (surj j) (h j) (hc j)⟩

end Cartier473


