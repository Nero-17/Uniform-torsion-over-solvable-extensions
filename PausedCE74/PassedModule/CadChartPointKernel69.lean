import Q473Plus.Cad.FramedSpectrum

open MvPolynomial
namespace Q473Plus.Cad

variable {K D : Type} [Field K] [CommRing D] [Algebra K D] {n : ℕ}

theorem chart_generators_point_ext69 (a : Fin n → D)
    (gen : Algebra.adjoin K (Set.range a) = ⊤)
    (z z' : D →ₐ[K] K) :
    z = z' ↔ ∀ i, z (a i) = z' (a i) := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    have same : z.comp (aeval (R := K) a) = z'.comp (aeval (R := K) a) := by
      ext i
      simp only [AlgHom.comp_apply, aeval_X]
      exact h i
    rw [Algebra.adjoin_range_eq_range_aeval] at gen
    apply DFunLike.ext
    intro r
    have mem : r ∈ (aeval (R := K) a).range := by rw [gen]; trivial
    obtain ⟨P,rfl⟩ := mem
    exact DFunLike.congr_fun same P

theorem chart_generators_kernel69 (a : Fin n → D)
    (gen : Algebra.adjoin K (Set.range a) = ⊤)
    (z z' : D →ₐ[K] K) :
    RingHom.ker z.toRingHom ≤ RingHom.ker z'.toRingHom ↔ z = z' := by
  constructor
  · intro inc
    apply (chart_generators_point_ext69 a gen z z').mpr
    intro i
    have mem : a i - algebraMap K D (z (a i)) ∈ RingHom.ker z.toRingHom := by
      change z (a i - algebraMap K D (z (a i))) = 0
      rw [map_sub,z.commutes,Algebra.algebraMap_self_apply,sub_self]
    have hz := inc mem
    change z' (a i - algebraMap K D (z (a i))) = 0 at hz
    rw [map_sub,z'.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] at hz
    exact hz.symm
  · rintro rfl
    exact le_rfl

theorem chart_coordinate_kernel_collision69 {k S : Type} [Field k] [CommRing S]
    (Q : MvPolynomial (Fin n) k →+* S) (onto : Function.Surjective Q)
    (v v' : S →+* k) (w w' : Fin n → k)
    (ev : ∀ P, v (Q P) = eval w P) (ev' : ∀ P, v' (Q P) = eval w' P) :
    (RingHom.ker v ≤ RingHom.ker v' ↔ w = w') ∧ (w = w' ↔ v = v') := by
  have recover : RingHom.ker v ≤ RingHom.ker v' → w = w' := by
    intro inc
    funext i
    have mem : Q (X i - C (w i)) ∈ RingHom.ker v := by
      change v (Q (X i - C (w i))) = 0
      rw [ev,map_sub,eval_X,eval_C,sub_self]
    have h := inc mem
    change v' (Q (X i - C (w i))) = 0 at h
    rw [ev',map_sub,eval_X,eval_C,sub_eq_zero] at h
    exact h.symm
  have lift : w = w' → v = v' := by
    intro hw
    apply DFunLike.ext
    intro r
    obtain ⟨P,rfl⟩ := onto r
    rw [ev,ev',hw]
  exact ⟨⟨recover,fun h => by rw [lift h]⟩,
    ⟨lift,fun h => recover (by rw [h])⟩⟩

end Q473Plus.Cad
