import Q473Plus.Effect.HyperplaneCartier
import Q473Plus.Effect.QuotientDivisor

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Atlas.Query

theorem quotient_divisor_sections {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (surj : Function.Surjective π) (D J : Ideal R)
    (ker : RingHom.ker π = D) (a : R) (n : ℕ) :
    (J.map π) ^ n = Ideal.span {π a} ↔
      (J.map (Ideal.Quotient.mk D)) ^ n = Ideal.span {Ideal.Quotient.mk D a} := by
  have e : Ideal.span {π a} = Ideal.map π (Ideal.span {a}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [quotient_divisor, ← Ideal.map_pow, e, ← (Ideal.comap_injective_of_surjective π surj).eq_iff,
    Ideal.comap_map_of_surjective' π surj, Ideal.comap_map_of_surjective' π surj, ker]

theorem quotient_cartier_cover {X : Scheme.{0}} [IsIntegral X] (I : X.IdealSheafData)
    {ι : Type} (U : ι → X.affineOpens) {R : ι → Type} [∀ i, CommRing (R i)]
    (π : ∀ i, R i →+* Γ(X,(U i).1)) (surj : ∀ i, Function.Surjective (π i))
    (D J : ∀ i, Ideal (R i)) (ker : ∀ i, RingHom.ker (π i) = D i)
    (ideal : ∀ i, (J i).map (π i) = I.ideal (U i))
    (a : ∀ i, R i) (ha : ∃ i, a i ∉ D i) {n : ℕ} (hn : 0 < n)
    (h : ∀ i, ((J i).map (Ideal.Quotient.mk (D i))) ^ n =
      Ideal.span {Ideal.Quotient.mk (D i) (a i)}) (i : ι) (z : X) (hz : z ∈ (U i).1) :
    ∃ V : X.affineOpens, V ≤ U i ∧ z ∈ V.1 ∧ ∃ t : Γ(X,V.1),
      I.ideal V = Ideal.span {t} ∧ IsRegular t ∧
      ∃ e : Γ(X,V.1) ≃ₗ[Γ(X,V.1)] I.ideal V, ∀ b, (e b : Γ(X,V.1)) = b * t := by
  refine hyperplane_cartier_cover I U (fun j => π j (a j)) ?_ hn ?_ i z hz
  · obtain ⟨j,hj⟩ := ha
    rw [← ker j, RingHom.mem_ker] at hj
    exact ⟨j,hj⟩
  · intro j
    rw [← ideal j]
    exact (quotient_divisor_sections (π j) (surj j) (D j) (J j) (ker j) (a j) n).mpr (h j)
end Q473Plus.Effect.Payload
