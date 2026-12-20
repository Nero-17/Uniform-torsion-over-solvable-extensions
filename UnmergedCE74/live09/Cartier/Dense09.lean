import GermDense04
import GermLocal04

open AlgebraicGeometry TopologicalSpace

namespace Cartier473

theorem fiber_colon09 {R S : Type*} [CommRing R] [CommRing S]
    (J : Ideal R) (h : R) (e : (R ⧸ J) ≃+* S) :
    {x : R | h * x ∈ J} = (J : Set R) ↔
      Function.Injective (fun t : S => e (Ideal.Quotient.mk J h) * t) := by
  refine ⟨germ_local04 J h e, fun hs => (chart_colon_eq_iff_injective J h).mpr ?_⟩
  intro a b hab
  apply e.injective
  apply hs
  change Ideal.Quotient.mk J h * a = Ideal.Quotient.mk J h * b at hab
  simpa only [map_mul] using congrArg e hab

theorem fiber_support09 {X : Scheme.{0}} (H : X.IdealSheafData)
    (U : X.affineOpens) {R : Type*} [CommRing R] (J : Ideal R) (h : R)
    (e : (R ⧸ J) ≃+* Γ(X, U.1))
    (eq : H.ideal U = Ideal.span {e (Ideal.Quotient.mk J h)})
    (hc : {x : R | h * x ∈ J} = (J : Set R)) :
    Dense {x : ↥(U.1) | x.val ∈ X.basicOpen (e (Ideal.Quotient.mk J h))} ∧
      Dense ((Subtype.val : ↥(U.1) → X) ⁻¹' ((H.support : Set X)ᶜ)) := by
  have hs := (fiber_colon09 J h e).mp hc
  exact ⟨actual_affine_basic_dense U _ hs, germ_dense04_chart H U _ eq hs⟩

theorem fiber_avoids09 {B : Type*} (X : B → Scheme.{0})
    (H : ∀ b, (X b).IdealSheafData) {ι : B → Type*}
    (U : ∀ b, ι b → (X b).affineOpens)
    (cover : ∀ b (x : X b), ∃ i, x ∈ (U b i).1)
    {R : ∀ b, ι b → Type*} [∀ b i, CommRing (R b i)]
    (J : ∀ b i, Ideal (R b i)) (h : ∀ b i, R b i)
    (e : ∀ b i, (R b i ⧸ J b i) ≃+* Γ(X b, (U b i).1))
    (eq : ∀ b i, (H b).ideal (U b i) = Ideal.span {e b i (Ideal.Quotient.mk (J b i) (h b i))})
    (hc : ∀ b i, {x : R b i | h b i * x ∈ J b i} = (J b i : Set (R b i)))
    (b : B) [NoetherianSpace (X b)] :
    ∀ C ∈ irreducibleComponents (X b), ¬ C ⊆ ((H b).support : Set (X b)) := by
  refine input_dense_avoids (fun i => (U b i).1) (cover b) (H b) ?_
  intro i
  exact (fiber_support09 (H b) (U b i) (J b i) (h b i) (e b i) (eq b i) (hc b i)).2

end Cartier473
