import CadChartPointKernel69
import Q473Plus.Effect.AtlasRatio

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q473Plus.Cad

theorem chart_open_point90 {k S : Type} [Field k] [CommRing S]
    {X : Scheme.{0}} (j : Spec (CommRingCat.of S) ⟶ X) [IsOpenImmersion j]
    {n : ℕ} (Q : MvPolynomial (Fin n) k →+* S) (onto : Function.Surjective Q)
    (v v' : S →+* k) (w w' : Fin n → k)
    (ev : ∀ P, v (Q P) = eval w P) (ev' : ∀ P, v' (Q P) = eval w' P) :
    (Spec.map (CommRingCat.ofHom v) ≫ j = Spec.map (CommRingCat.ofHom v') ≫ j ↔
      Spec.map (CommRingCat.ofHom v) = Spec.map (CommRingCat.ofHom v')) ∧
    (RingHom.ker v ≤ RingHom.ker v' →
      Spec.map (CommRingCat.ofHom v) ≫ j = Spec.map (CommRingCat.ofHom v') ≫ j) := by
  constructor
  · constructor
    · intro h
      exact (cancel_mono j).mp h
    · intro h
      rw [h]
  · intro inc
    obtain ⟨coordinates,values⟩ :=
      chart_coordinate_kernel_collision69 Q onto v v' w w' ev ev'
    have same := values.mp (coordinates.mp inc)
    subst v'
    rfl

theorem chart_base_separates90 {k R S : Type} [Field k] [CommRing R] [CommRing S]
    {n : ℕ} (Q : MvPolynomial (Fin n) k →+* S) (onto : Function.Surjective Q)
    (base : R →+* S) (v v' : S →+* k) (w w' : Fin n → k)
    (ev : ∀ P, v (Q P) = eval w P) (ev' : ∀ P, v' (Q P) = eval w' P)
    (lift : ∀ i, ∃ r, base r = Q (X i)) :
    v.comp base = v'.comp base ↔ v = v' := by
  constructor
  · intro h
    apply (chart_coordinate_kernel_collision69 Q onto v v' w w' ev ev').2.mp
    funext i
    obtain ⟨r,hr⟩ := lift i
    have eq : v (base r) = v' (base r) := DFunLike.congr_fun h r
    rw [hr,ev,ev',eval_X,eval_X] at eq
    exact eq
  · intro h
    rw [h]

end Q473Plus.Cad
