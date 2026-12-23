import Mathlib

open Polynomial
open scoped TensorProduct nonZeroDivisors
namespace Q473.Strata968

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

set_option backward.isDefEq.respectTransparency false in
theorem constantDomain (A E : Type*) [CommRing A] [IsDomain A] [Field E]
    [Algebra k A] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
    [IsFractionRing A E] [IsDomain (Ω ⊗[k] A)] : IsDomain (Ω ⊗[k] E) := by
  letI : Algebra (Ω ⊗[k] A) (Ω ⊗[k] E) :=
    (Algebra.TensorProduct.map (AlgHom.id k Ω) (IsScalarTower.toAlgHom k A E)).toAlgebra
  haveI : IsScalarTower Ω (Ω ⊗[k] A) (Ω ⊗[k] E) :=
    .of_algebraMap_eq <| by intro; simp [RingHom.algebraMap_toAlgebra]
  haveI := IsLocalization.tensorProduct_tensorProduct_right k Ω A⁰ E
    (by ext; simp [RingHom.algebraMap_toAlgebra])
  let i : A →ₐ[k] Ω ⊗[k] A := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k Ω).injective
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := A⁰.map i) _
  rintro _ ⟨x,hx,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun h => nonZeroDivisors.ne_zero hx (hi (h.trans (map_zero i).symm)))

variable {R K E : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
  [Field K] [Field E] [Algebra k R] [Algebra k K] [Algebra k E]
  [Algebra R K] [IsFractionRing R K] [IsScalarTower k R K]
  [Algebra K E] [IsScalarTower k K E]

set_option backward.isDefEq.respectTransparency false in
theorem equationEmbedding (q : R[X]) (p : K[X]) (hq : q.IsPrimitive)
    (ha : Associated (q.map (algebraMap R K)) p) (e : AdjoinRoot p ≃ₐ[K] E) :
    ∃ j : AdjoinRoot q →ₐ[k] E, Function.Injective j ∧
      j (AdjoinRoot.root q) = e (AdjoinRoot.root p) ∧
      ∀ g, j (AdjoinRoot.mk q g) = 0 ↔ q ∣ g := by
  let f := AdjoinRoot.mapAlgHom (IsScalarTower.toAlgHom k R K) q p ha.symm.dvd
  let j := (e.restrictScalars k).toAlgHom.comp f
  have he : f.toRingHom.comp (AdjoinRoot.mk q) =
      (AdjoinRoot.mk p).comp (Polynomial.mapRingHom (algebraMap R K)) := by
    ext <;> simp [f, AdjoinRoot.mk_C]
  have ker (g : R[X]) : j (AdjoinRoot.mk q g) = 0 ↔ q ∣ g := by
    change e (f (AdjoinRoot.mk q g)) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff]
    have hg := DFunLike.congr_fun he g
    change f (AdjoinRoot.mk q g) = AdjoinRoot.mk p (g.map (algebraMap R K)) at hg
    rw [hg, AdjoinRoot.mk_eq_zero, hq.dvd_iff_fraction_map_dvd_fraction_map K]
    exact ⟨fun h => ha.dvd.trans h, fun h => ha.symm.dvd.trans h⟩
  refine ⟨j, ?_, ?_, ker⟩
  · apply (injective_iff_map_eq_zero j).mpr
    intro x
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact fun h => AdjoinRoot.mk_eq_zero.mpr ((ker g).mp h)
  · change e (AdjoinRoot.map (algebraMap R K) q p ha.symm.dvd (AdjoinRoot.root q)) = _
    rw [AdjoinRoot.map_root]

set_option backward.isDefEq.respectTransparency false in
theorem extendDomain {B : Type*} [CommRing B] [Algebra k B]
    [IsDomain (Ω ⊗[k] E)] (j : B →ₐ[k] E) (hj : Function.Injective j) :
    IsDomain (Ω ⊗[k] B) := by
  let f := Algebra.TensorProduct.map (AlgHom.id k Ω) j
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) j.toLinearMap hj
  exact hf.isDomain f.toRingHom

set_option backward.isDefEq.respectTransparency false in
theorem geometricEquation (A : Type*) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra A E] [IsScalarTower k A E] [IsFractionRing A E]
    [IsDomain (Ω ⊗[k] A)] (q : R[X]) (p : K[X]) (hq : q.IsPrimitive)
    (hp : Irreducible p) (ha : Associated (q.map (algebraMap R K)) p)
    (e : AdjoinRoot p ≃ₐ[K] E) :
    Irreducible (q.map (Algebra.TensorProduct.includeRight : R →ₐ[k] Ω ⊗[k] R).toRingHom) := by
  haveI := constantDomain (k := k) (Ω := Ω) A E
  let r := (IsScalarTower.toAlgHom k K E).comp (IsScalarTower.toAlgHom k R K)
  have hr : Function.Injective r := (algebraMap K E).injective.comp (IsFractionRing.injective R K)
  haveI := extendDomain (Ω := Ω) r hr
  obtain ⟨j,hj,_,_⟩ := equationEmbedding (k := k) q p hq ha e
  haveI := extendDomain (Ω := Ω) j hj
  let i : R →ₐ[k] Ω ⊗[k] R := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k Ω).injective
  have nz : q.map i.toRingHom ≠ 0 := by
    intro h
    have hq0 := Polynomial.map_injective i.toRingHom hi (h.trans (Polynomial.map_zero _).symm)
    exact (ha.irreducible_iff.mpr hp).ne_zero (by rw [hq0, Polynomial.map_zero])
  let u := AdjoinRoot.tensorAlgEquiv (R := k) (T := Ω) q (q.map i.toRingHom) rfl
  have hd : IsDomain (AdjoinRoot (q.map i.toRingHom)) :=
    u.symm.injective.isDomain u.symm.toAlgHom.toRingHom
  exact ((Ideal.span_singleton_prime nz).mp
    ((Ideal.Quotient.isDomain_iff_prime (Ideal.span {q.map i.toRingHom})).mp hd)).irreducible

end Q473.Strata968