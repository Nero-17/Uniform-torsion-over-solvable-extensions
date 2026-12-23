import Mathlib

open Polynomial IsLocalization
open scoped nonZeroDivisors

namespace Q473.Strata968

set_option backward.isDefEq.respectTransparency false in
theorem rootFractions {R K E : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra K E]
    (q : R[X]) (p : K[X]) (ha : Associated (q.map (algebraMap R K)) p)
    (e : AdjoinRoot p ≃ₐ[K] E) :
    let j := e.toAlgHom.toRingHom.comp (AdjoinRoot.map (algebraMap R K) q p ha.symm.dvd)
    ∀ z : E, ∃ (g : R[X]) (d : R), d ≠ 0 ∧
      j (AdjoinRoot.mk q g) = algebraMap K E (algebraMap R K d) * z ∧
      j (AdjoinRoot.mk q (C d)) ≠ 0 ∧
      j (AdjoinRoot.mk q (C d)) = algebraMap K E (algebraMap R K d) := by
  intro j z
  let f := AdjoinRoot.map (algebraMap R K) q p ha.symm.dvd
  have he : f.comp (AdjoinRoot.mk q) =
      (AdjoinRoot.mk p).comp (Polynomial.mapRingHom (algebraMap R K)) := by
    ext <;> simp [f, AdjoinRoot.mk_C]
  have eval (g : R[X]) : j (AdjoinRoot.mk q g) =
      e (AdjoinRoot.mk p (g.map (algebraMap R K))) :=
    congrArg e (DFunLike.congr_fun he g)
  obtain ⟨u, hu⟩ := (show Function.Surjective (AdjoinRoot.mk p) from
    AdjoinRoot.mk_surjective) (e.symm z)
  obtain ⟨d, hd, h⟩ := integerNormalization_spec R⁰ u
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdK : algebraMap R K d ≠ 0 :=
    fun hzero => hd0 (IsFractionRing.injective R K (hzero.trans (map_zero _).symm))
  have const : e (AdjoinRoot.mk p (C (algebraMap R K d))) =
      algebraMap K E (algebraMap R K d) := e.commutes _
  have den : j (AdjoinRoot.mk q (C d)) = algebraMap K E (algebraMap R K d) := by
    rw [eval, Polynomial.map_C, const]
  refine ⟨integerNormalization R⁰ u, d, hd0, ?_, ?_, den⟩
  · rw [eval, h, map_mul, map_mul, const, hu, e.apply_symm_apply]
  · rw [den]
    exact fun hzero => hdK ((algebraMap K E).injective (hzero.trans (map_zero _).symm))

private theorem polynomialImageMem {k R D : Type*} [Field k] [CommRing R]
    [CommRing D] [Algebra k D] (U : Subalgebra k D) (φ : R[X] →+* D)
    (hc : ∀ r : R, φ (C r) ∈ U) (hx : φ X ∈ U) (g : R[X]) : φ g ∈ U := by
  refine Polynomial.induction_on' (motive := fun a => φ a ∈ U) g ?_ ?_
  · intro a b ha hb
    rw [_root_.map_add φ a b]
    exact U.add_mem ha hb
  · intro n r
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul φ, _root_.map_pow φ]
    exact U.mul_mem (hc r) (U.pow_mem hx n)

private theorem generateImage {k R D : Type*} [Field k] [CommRing R] [Algebra k R]
    [CommRing D] [Algebra k D] (S : Finset R) (hs : Algebra.adjoin k (S : Set R) = ⊤)
    (c : R →ₐ[k] D) (φ : R[X] →+* D) (surj : Function.Surjective φ)
    (hc : ∀ r, φ (C r) = c r) (T : Finset D) (hx : φ X ∈ T)
    (ht : ∀ r ∈ S, c r ∈ T) : Algebra.adjoin k (T : Set D) = ⊤ := by
  let U := Algebra.adjoin k (T : Set D)
  have h : Algebra.adjoin k (S : Set R) ≤ U.comap c := by
    apply Algebra.adjoin_le
    intro r hr
    exact show c r ∈ U from Algebra.subset_adjoin (ht r hr)
  rw [hs] at h
  have hconst (r : R) : φ (C r) ∈ U := by
    rw [hc]
    exact h (show r ∈ (⊤ : Subalgebra k R) from trivial)
  apply top_unique
  intro t _
  obtain ⟨g, rfl⟩ := surj t
  exact polynomialImageMem U φ hconst (Algebra.subset_adjoin hx) g

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem rootImageGenerators {k R K E : Type*} [Field k] [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra K E]
    [Algebra k R] [Algebra k K] [Algebra k E]
    [IsScalarTower k R K] [IsScalarTower k K E]
    (q : R[X]) (p : K[X]) (ha : Associated (q.map (algebraMap R K)) p)
    (e : AdjoinRoot p ≃ₐ[K] E) (S : Finset R)
    (hs : Algebra.adjoin k (S : Set R) = ⊤) :
    let j := e.toAlgHom.toRingHom.comp (AdjoinRoot.map (algebraMap R K) q p ha.symm.dvd)
    ∃ J : AdjoinRoot q →ₐ[k] E, J.toRingHom = j ∧
      ∃ T : Finset J.range,
        (∀ t : J.range, t ∈ T ↔ (t : E) = e (AdjoinRoot.root p) ∨
          ∃ r ∈ S, (t : E) = algebraMap K E (algebraMap R K r)) ∧
        Algebra.adjoin k (T : Set J.range) = ⊤ ∧
        ∀ z : E, ∃ b d : J.range, d ≠ 0 ∧ (b : E) = (d : E) * z := by
  classical
  intro j
  have jc (r : R) : j (AdjoinRoot.of q r) = algebraMap K E (algebraMap R K r) := by
    change e (AdjoinRoot.map (algebraMap R K) q p ha.symm.dvd (AdjoinRoot.of q r)) = _
    rw [AdjoinRoot.map_of]
    exact e.commutes _
  have jr : j (AdjoinRoot.root q) = e (AdjoinRoot.root p) := by
    change e (AdjoinRoot.map (algebraMap R K) q p ha.symm.dvd (AdjoinRoot.root q)) = _
    rw [AdjoinRoot.map_root]
  let J : AdjoinRoot q →ₐ[k] E := { j with
    commutes' := by
      intro x
      change j (AdjoinRoot.of q (algebraMap k R x)) = algebraMap k E x
      rw [jc, ← IsScalarTower.algebraMap_apply k R K,
        ← IsScalarTower.algebraMap_apply k K E] }
  let F := J.rangeRestrict
  let c : R →ₐ[k] J.range := F.comp (IsScalarTower.toAlgHom k R (AdjoinRoot q))
  let u := F (AdjoinRoot.root q)
  let T := insert u (S.image c)
  refine ⟨J, rfl, T, ?_, ?_, ?_⟩
  · intro t
    change t ∈ insert u (S.image c) ↔ _
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Or.inl jr
      · exact Or.inr ⟨r, hr, jc r⟩
    · rintro (h | ⟨r, hr, h⟩)
      · exact Or.inl (Subtype.ext (h.trans jr.symm))
      · exact Or.inr ⟨r, hr, Subtype.ext ((jc r).trans h.symm)⟩
  · refine generateImage S hs c (F.toRingHom.comp (AdjoinRoot.mk q)) ?_
      (fun _ => rfl) T (Finset.mem_insert_self u (S.image c)) ?_
    · exact J.rangeRestrict_surjective.comp
        (show Function.Surjective (AdjoinRoot.mk q) from AdjoinRoot.mk_surjective)
    · exact fun r hr => Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hr)
  · intro z
    obtain ⟨g, d, _, h, hd, he⟩ := rootFractions q p ha e z
    refine ⟨F (AdjoinRoot.mk q g), F (AdjoinRoot.mk q (C d)), ?_, ?_⟩
    · intro h0
      have hv := congrArg (fun t : J.range => (t : E)) h0
      exact hd hv
    · exact h.trans (congrArg (fun x : E => x * z) he.symm)

#print axioms rootImageGenerators
end Q473.Strata968
