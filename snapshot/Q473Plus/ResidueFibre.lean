import Q473Plus.BettiLaws
namespace Q473Plus

theorem residue_fibre {k K L : Type} [Field k] [Field K] [NumberField k] [NumberField K]
    [Algebra k K] [Group L] {d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    (f : K →ₐ[k] AlgebraicClosure k)
    (e : AlgebraicClosure K ≃+* AlgebraicClosure k)
    (he : ∀ a, e (algebraMap K _ a) = f a)
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* L)
    (τ : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →* L) (b : L)
    (comm : ∀ (s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (t : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k), (∀ z, e (s z) = t (e z)) → b * ρ s = τ t * b) :
    ∃ E : IntermediateField k (AlgebraicClosure k), FiniteDimensional k E ∧
      Module.finrank k E ≤ d ∧ ((MulAut.conj b).toMonoidHom.comp ρ).range =
        E.fixingSubgroup.map τ := by
  let : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  let u : K ≃ₐ[k] f.fieldRange := AlgEquiv.ofInjectiveField f
  refine ⟨f.fieldRange, Module.Finite.of_injective u.symm.toLinearMap u.symm.injective, ?_, ?_⟩
  · rw [← u.toLinearEquiv.finrank_eq]
    rw [← Module.finrank_mul_finrank ℚ k K] at hd
    exact (Nat.le_mul_of_pos_left _ (Module.finrank_pos (R := ℚ) (M := k))).trans hd
  have eq (s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (t : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (h : ∀ z, e (s z) = t (e z)) :
      ((MulAut.conj b).toMonoidHom.comp ρ) s = τ t := by
    change b * ρ s * b⁻¹ = _
    rw [comm s t h, mul_inv_cancel_right]
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    let v := e.symm.trans (s.toRingEquiv.trans e)
    have fix (a : K) : v (f a) = f a := by
      change e (s (e.symm (f a))) = _
      rw [← he,e.symm_apply_apply,s.commutes]
    let t : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k :=
      { v with
        commutes' := fun a => by
          change v (algebraMap k _ a) = algebraMap k _ a
          rw [← f.commutes, fix] }
    refine ⟨t, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_, (eq s t ?_).symm⟩
    · rintro _ ⟨a,rfl⟩
      exact fix a
    · intro z
      change _ = e (s (e.symm (e z)))
      rw [e.symm_apply_apply]
  · rintro ⟨t,ht,rfl⟩
    let s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
      { e.trans (t.toRingEquiv.trans e.symm) with
        commutes' := by
          intro a
          change e.symm (t (e (algebraMap K _ a))) = _
          apply e.injective
          rw [e.apply_symm_apply,he]
          exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp ht _ ⟨a,rfl⟩ }
    refine ⟨s,eq s t ?_⟩
    intro z
    exact e.apply_symm_apply _
end Q473Plus
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height
variable {g d : ℕ}

open Q473.PrimeBridge

theorem bettiFamily_of_residue {p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* (Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]))
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K)

    (lift : ∀ i : Member g d, ∃ (x : X) (_ : Algebra (k x) i.K)
        (f : i.K →ₐ[k x] AlgebraicClosure (k x))
        (e : AlgebraicClosure i.K ≃+* AlgebraicClosure (k x))
        (b : Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]),
        (∀ a, e (algebraMap i.K _ a) = f a) ∧
        ∀ (s : AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) (u : AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)),
          (∀ z, e (s z) = u (e z)) →
          b * zarhinRep analytic i (dual i) s = τ x u * b) :
    BettiFamily g d p analytic := by
  refine .family dual k τ cont t ht K r hr deg bound real ?_
  intro i
  obtain ⟨x,alg,f,e,b,he,h⟩ := lift i
  obtain ⟨E,fd,bd,eq⟩ := residue_fibre i.degree f e he (zarhinRep analytic i (dual i)) (τ x) b h
  exact ⟨x,E,fd,bd,b,eq⟩
end Q473Plus
