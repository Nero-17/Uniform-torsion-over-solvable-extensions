import Q473Plus.Effect.HyperplaneQuery

namespace Q473Plus.Effect.Atlas.Query

section
variable {A B : Type*} [CommRing A] [CommRing B]

theorem divisor_power_push (φ : A →+* B) (J : Ideal A) (a : A) (q : ℕ)
    (h : J ^ q = Ideal.span {a}) :
    (J.map φ) ^ q = Ideal.span {φ a} := by
  rw [← Ideal.map_pow, h, Ideal.map_span, Set.image_singleton]

theorem divisor_power_equiv (e : A ≃+* B) (J : Ideal A) (a : A) (q : ℕ) :
    (J.map e.toRingHom) ^ q = Ideal.span {e a} ↔ J ^ q = Ideal.span {a} := by
  refine ⟨fun h => ?_, divisor_power_push e.toRingHom J a q⟩
  have back := divisor_power_push e.symm.toRingHom (J.map e.toRingHom) (e a) q h
  have inv : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by
    ext t
    exact e.symm_apply_apply t
  rw [Ideal.map_map, inv, Ideal.map_id] at back
  change J ^ q = Ideal.span {e.symm (e a)} at back
  rwa [e.symm_apply_apply] at back

theorem divisor_quotient_push (D J : Ideal A) (E K : Ideal B)
    (φ : (A ⧸ D) →+* (B ⧸ E)) (a : A) (b : B) (q : ℕ)
    (ideal : (J.map (Ideal.Quotient.mk D)).map φ = K.map (Ideal.Quotient.mk E))
    (section_eq : Ideal.span {φ (Ideal.Quotient.mk D a)} =
      Ideal.span {Ideal.Quotient.mk E b})
    (h : (J.map (Ideal.Quotient.mk D)) ^ q = Ideal.span {Ideal.Quotient.mk D a}) :
    (K.map (Ideal.Quotient.mk E)) ^ q = Ideal.span {Ideal.Quotient.mk E b} := by
  rw [← ideal, ← section_eq]
  exact divisor_power_push φ _ _ q h

end

open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {m l r : ℕ}

theorem hyperplaneQuery_transform [Infinite Ω] (ref : HermannBound Ω)
    (c : R → k) (one : R) (hc : c one = 1)
    (a : Fin l → Formula (R ⊕ I) (Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (q : ℕ) (x y : I → Ω)
    (pass : holds c (hyperplaneQuery one a g q) x)
    (transport : ∀ h : Fin r → Ω, h ≠ 0 → ∃ t : Fin r → Ω, t ≠ 0 ∧
      ∀ j : Fin r, ∃ i : Fin r,
        let D := equations (familyCoeff c x) (normalizedEquations (.inl one) a i)
        let E := equations (familyCoeff c y) (normalizedEquations (.inl one) a j)
        ∃ φ : (MvPolynomial (Fin r) Ω ⧸ D) →+* (MvPolynomial (Fin r) Ω ⧸ E),
          ((equations (familyCoeff c x) g).map (Ideal.Quotient.mk D)).map φ =
            (equations (familyCoeff c y) g).map (Ideal.Quotient.mk E) ∧
          Ideal.span {φ (Ideal.Quotient.mk D (∑ u, C (h u) * X u))} =
            Ideal.span {Ideal.Quotient.mk E (∑ u, C (t u) * X u)}) :
    holds c (hyperplaneQuery one a g q) y := by
  obtain ⟨h, hn, eq⟩ := (hyperplaneQuery_spec ref c one hc a g q x).mp pass
  obtain ⟨t, tn, local_map⟩ := transport h hn
  refine (hyperplaneQuery_spec ref c one hc a g q y).mpr ⟨t, tn, ?_⟩
  intro j
  obtain ⟨i, φ, hi, hs⟩ := local_map j
  exact divisor_quotient_push _ _ _ _ φ _ _ q hi hs (eq i)

end Q473Plus.Effect.Atlas.Query

