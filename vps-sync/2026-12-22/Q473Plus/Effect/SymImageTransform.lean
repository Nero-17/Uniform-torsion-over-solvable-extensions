import Q473Plus.Effect.SymTransform

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Matrix
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {m r : ℕ}

noncomputable def symPull (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    MvPolynomial (Fin r) Ω →ₐ[Ω] MvPolynomial (Fin r) Ω :=
  aeval fun i => ∑ j : Fin r, C (f.symm (Pi.single j 1) i) * X j

noncomputable def symMatrixPull (M : (Matrix (Fin r) (Fin r) Ω)ˣ) :
    MvPolynomial (Fin r) Ω →ₐ[Ω] MvPolynomial (Fin r) Ω :=
  aeval fun j => ∑ l, C (M.val j l) * X l

theorem symPull_eval (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (z : Fin r → Ω) (P : MvPolynomial (Fin r) Ω) :
    aeval z (symPull f P) = aeval (f.symm z) P := by
  have e : (aeval z).comp (symPull f) = aeval (f.symm z) := by
    ext i
    simp only [AlgHom.comp_apply, symPull, aeval_X, map_sum, map_mul, aeval_C]
    have h : (∑ j : Fin r, z j • (Pi.single j 1 : Fin r → Ω)) = z := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← h, map_sum, Finset.sum_apply]
    simp [mul_comm]
  exact DFunLike.congr_fun e P

theorem symMatrixPull_eval (M : (Matrix (Fin r) (Fin r) Ω)ˣ)
    (z : Fin r → Ω) (P : MvPolynomial (Fin r) Ω) :
    aeval z (symMatrixPull M P) = aeval (M.val *ᵥ z) P := by
  have e : (aeval z).comp (symMatrixPull M) = aeval (M.val *ᵥ z) := by
    ext i
    simp only [AlgHom.comp_apply, symMatrixPull, aeval_X, map_sum, map_mul, aeval_C,
      Matrix.mulVec, dotProduct] <;> rfl
  exact DFunLike.congr_fun e P

theorem symImage_map (c : R → k) (g : Fin m → Formula (R ⊕ I) (Fin r))
    (x : I → Ω) (M : (Matrix (Fin r) (Fin r) Ω)ˣ) :
    symImage c g x M = Ideal.map (symMatrixPull M).toRingHom (equations (familyCoeff c x) g) := by
  rw [equations, Ideal.map_span, ← Set.range_comp]
  rfl

variable [Infinite Ω]

theorem symPull_ideal_injective (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    Function.Injective (Ideal.map (symPull f).toRingHom) := by
  have e : (symPull f.symm).toRingHom.comp (symPull f).toRingHom =
      RingHom.id (MvPolynomial (Fin r) Ω) := by
    apply RingHom.ext
    intro P
    apply MvPolynomial.funext
    intro z
    change aeval z (symPull f.symm (symPull f P)) = aeval z P
    rw [symPull_eval, symPull_eval, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
  have left : Function.LeftInverse (Ideal.map (symPull f.symm).toRingHom)
      (Ideal.map (symPull f).toRingHom) := by
    intro J
    rw [Ideal.map_map, e, Ideal.map_id]
  exact left.injective

theorem symImage_transform (c : R → k) (g : Fin m → Formula (R ⊕ I) (Fin r))
    (x y : I → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : Ideal.map (symPull f).toRingHom (equations (familyCoeff c x) g) =
      equations (familyCoeff c y) g)
    (M N : (Matrix (Fin r) (Fin r) Ω)ˣ)
    (comm : ∀ u, N.val *ᵥ f u = f (M.val *ᵥ u)) :
    Ideal.map (symPull f).toRingHom (symImage c g x M) = symImage c g y N := by
  have e : (symPull f).toRingHom.comp (symMatrixPull M).toRingHom =
      (symMatrixPull N).toRingHom.comp (symPull f).toRingHom := by
    apply RingHom.ext
    intro P
    apply MvPolynomial.funext
    intro z
    change aeval z (symPull f (symMatrixPull M P)) = aeval z (symMatrixPull N (symPull f P))
    rw [symPull_eval, symMatrixPull_eval, symMatrixPull_eval, symPull_eval]
    obtain ⟨u, rfl⟩ := f.surjective z
    rw [comm, f.symm_apply_apply, f.symm_apply_apply]
  rw [symImage_map, symImage_map, ← eq, Ideal.map_map, Ideal.map_map, e]

end Q473Plus.Effect.Atlas.Query

