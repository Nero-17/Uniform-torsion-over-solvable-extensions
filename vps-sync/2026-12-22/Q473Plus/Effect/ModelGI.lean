import Q473Plus.Effect.SpreadChart
import Q473Plus.Effect.NonemptyBasic
import Q473Plus.Effect.UniformDropField
namespace Q473Plus.Effect.RelativeConstants
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 1500000
variable {A B K : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Field K] [Algebra A K] [IsFractionRing A K]
    [IsNoetherianRing A] [Algebra.FiniteType A B]
theorem model_gi {J Ω : Type} [Finite J] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (inj : Function.Injective (algebraMap A B))
    (G : MvPolynomial J A) (pos : 0 < G.totalDegree)
    (irr : Irreducible (MvPolynomial.map (algebraMap K Ω) (MvPolynomial.map (algebraMap A K) G)))
    (x : K ⊗[A] B) (y : K ⊗[A] (MvPolynomial J A ⧸ Ideal.span {G})) (hx : x ≠ 0)
    (e : Localization.Away x ≃ₐ[K] Localization.Away y) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      ∀ r : ℕ, ringKrullDim (B ⊗[A] K) = r → IsReduced (E ⊗[A] B) →
      (∀ V ∈ irreducibleComponents (PrimeSpectrum (E ⊗[A] B)), r ≤ topologicalKrullDim ↥V) →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[A] B)))) := by
  obtain ⟨b,c,p,hp,hb,he⟩ := spread_nonempty_basic inj x y hx e
  obtain ⟨q,hq,hg⟩ := Atlas.Query.spread_geometric_hypersurface K Ω G pos irr
  obtain ⟨a,ha,hd,h⟩ := uniform_drop_field A K B inj b hb (p*q) (mul_ne_zero hp hq)
  refine ⟨a,ha,?_⟩
  intro E _ _ hn r hr red dim
  have hpq : algebraMap A E (p*q) ≠ 0 := by
    exact fun eq => hn (zero_dvd_iff.mp (eq ▸ (map_dvd (algebraMap A E) hd)))
  rw [map_mul,mul_ne_zero_iff] at hpq
  obtain ⟨nt,⟨i⟩⟩ := he E hpq.1
  have := hg E (algebraMap A E) hpq.2
  obtain ⟨u⟩ := equation_fiber E G
  obtain ⟨v⟩ := away_equiv u ((1 : E) ⊗ₜ[A] c)
  apply Payload.affine_open_gi _ _ (v.symm.trans i.symm) r dim
  rw [← hr]
  exact h E hn
#print axioms model_gi
theorem transport_model {A K J : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (G : MvPolynomial J A) (F : MvPolynomial J K)
    (c : A) (hc : c ≠ 0) (h : MvPolynomial.map (algebraMap A K) G =
      MvPolynomial.C (σ := J) (algebraMap A K c) * F) :
    Nonempty ((K ⊗[A] (MvPolynomial J A ⧸ Ideal.span {G})) ≃ₐ[K]
      (MvPolynomial J K ⧸ Ideal.span {F})) := by
  have u : IsUnit (MvPolynomial.C (σ := J) (algebraMap A K c)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc)).map _
  have eq : Ideal.span {MvPolynomial.map (algebraMap A K) G} = Ideal.span {F} := by
    rw [h,mul_comm]
    exact Ideal.span_singleton_eq_span_singleton.mpr (associated_mul_unit_left _ _ u)
  have he := equation_fiber K G
  rw [eq] at he
  exact he
#print axioms transport_model
theorem spread_affine_gi (K Ω : Type) [Field K] [CharZero K] [Algebra A K]
    [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [IsDomain (K ⊗[A] B)] [IsDomain ((K ⊗[A] B) ⊗[K] Ω)]
    (inj : Function.Injective (algebraMap A B)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      ∀ r : ℕ, ringKrullDim (B ⊗[A] K) = r → IsReduced (E ⊗[A] B) →
      (∀ V ∈ irreducibleComponents (PrimeSpectrum (E ⊗[A] B)), r ≤ topologicalKrullDim ↥V) →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[A] B)))) := by
  obtain ⟨n,f,t,_,_,s,a,F,ha,_,hi,e,j⟩ := normalized_chart K (K ⊗[A] B) Ω
  let P := MvPolynomial (Fin n) K
  let : Algebra P (K ⊗[A] B) := f.toRingHom.toAlgebra
  obtain ⟨b,⟨v⟩⟩ := normalized_chart_away K (Fin n) s a F e j
  obtain ⟨G,c,hc,hG,pos,irr⟩ := Atlas.Query.spread_irreducible_model A F hi
  obtain ⟨l⟩ := transport_model G F c hc hG
  obtain ⟨w⟩ := away_equiv (k := K) (T := K ⊗[A] (MvPolynomial (Option (Fin n)) A ⧸ Ideal.span {G})) l.symm b
  exact model_gi inj G pos irr (f a) (l.symm b) ha (v.symm.trans w)
#print axioms spread_affine_gi
end Q473Plus.Effect.RelativeConstants
