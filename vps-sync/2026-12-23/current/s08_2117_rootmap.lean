import Mathlib

open Polynomial
namespace Q473.CE74.RootMap2117

universe u v

theorem specialize {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) (f : R[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    {ι : Type*} (x : ι → AdjoinRoot f) (a b : AdjoinRoot f) (hab : a * b = 1) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (ψ : AdjoinRoot f →+* L),
      ψ.comp (AdjoinRoot.of f) = (algebraMap K L).comp φ ∧
      ψ a * ψ b = 1 ∧
      ∀ P Q : MvPolynomial ι R,
        MvPolynomial.eval₂Hom (AdjoinRoot.of f) x P =
          MvPolynomial.eval₂Hom (AdjoinRoot.of f) x Q →
        MvPolynomial.eval₂Hom ((algebraMap K L).comp φ) (fun i => ψ (x i)) P =
          MvPolynomial.eval₂Hom ((algebraMap K L).comp φ) (fun i => ψ (x i)) Q := by
  have hpos : 0 < (f.map φ).natDegree := by rw [hm.natDegree_map φ]; exact hd
  obtain ⟨q, hq, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos _ hpos) (hm.map φ).ne_zero
  letI : Fact (Irreducible q) := ⟨hq⟩
  let ψ := AdjoinRoot.map φ f q hdiv
  have he : ψ.comp (AdjoinRoot.of f) = (algebraMap K (AdjoinRoot q)).comp φ := by
    apply RingHom.ext
    intro r
    exact AdjoinRoot.map_of φ f q hdiv r
  refine ⟨AdjoinRoot q, inferInstance, inferInstance,
    (AdjoinRoot.powerBasis hq.ne_zero).finite, ψ, he, ?_, ?_⟩
  · rw [← map_mul, hab, map_one]
  · intro P Q h
    have hh := congrArg ψ h
    rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom, he] at hh
    exact hh

end Q473.CE74.RootMap2117
