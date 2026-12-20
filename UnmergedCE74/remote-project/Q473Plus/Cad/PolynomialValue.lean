import Mathlib
noncomputable section
open MvPolynomial
namespace Q473Plus.Cad
variable {G R L : Type} [CommRing R] [Algebra ℚ R] [Field L] [Algebra ℚ L]

open scoped Classical in
def polynomialValue (a : R → L) (w : G → L) (r : MvPolynomial G R) : L :=
  if h : ∃ f : R →ₐ[ℚ] L, ∀ z, a z = f z then
    MvPolynomial.eval₂ h.choose.toRingHom w r
  else 0

theorem polynomialValue_algHom (a : R →ₐ[ℚ] L) (w : G → L) :
    ∃ z : MvPolynomial G R →ₐ[ℚ] L, (∀ r, polynomialValue a w r = z r) ∧
      (∀ t, z (X t) = w t) ∧ ∀ r, z (C r) = a r := by
  let z : MvPolynomial G R →ₐ[ℚ] L :=
    { MvPolynomial.eval₂Hom a.toRingHom w with
      commutes' := fun q => by
        change MvPolynomial.eval₂Hom a.toRingHom w (algebraMap ℚ (MvPolynomial G R) q) = algebraMap ℚ L q
        rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C]
        exact a.commutes q }
  refine ⟨z,?_,?_,fun r => MvPolynomial.eval₂Hom_C a.toRingHom w r⟩
  · intro r
    have h : ∃ f : R →ₐ[ℚ] L, ∀ z, a z = f z := ⟨a,fun _ => rfl⟩
    rw [polynomialValue,dite_eq_left h,show h.choose = a from (AlgHom.ext h.choose_spec).symm]
    rfl
  · intro t
    change MvPolynomial.eval₂ a.toRingHom w (X t) = w t
    simp

theorem polynomialValue_transport [Group G] {a b : R → L} {w w' : G → L}
    (s : L ≃ₐ[ℚ] L) (u : R ≃ₐ[ℚ] R) (g : G)
    (v : MvPolynomial G R ≃ₐ[ℚ] MvPolynomial G R)
    (hb : ∀ r, b r = s (a (u r))) (hw : ∀ t, w' t = s (w (t*g⁻¹)))
    (hx : ∀ t, v (X t) = X (t*g⁻¹)) (hc : ∀ r, v (C r) = C (u r))
    (r : MvPolynomial G R) : polynomialValue b w' r = s (polynomialValue a w (v r)) := by
  by_cases ha : ∃ f : R →ₐ[ℚ] L, ∀ z, a z = f z
  · obtain ⟨f,hf⟩ := ha
    let j := s.toAlgHom.comp (f.comp u.toAlgHom)
    have ea : a = ⇑f := funext hf
    have eb : b = ⇑j := funext fun z => (hb z).trans (congrArg s (hf (u z)))
    obtain ⟨F,hF,FX,FC⟩ := polynomialValue_algHom f w
    obtain ⟨J,hJ,JX,JC⟩ := polynomialValue_algHom j w'
    rw [ea,eb,hF,hJ]
    have eq : J.toRingHom = s.toRingEquiv.toRingHom.comp
        (F.toRingHom.comp v.toRingEquiv.toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro z
        change J (C z) = s (F (v (C z)))
        rw [JC,hc,FC]
        rfl
      · intro t
        change J (X t) = s (F (v (X t)))
        rw [JX,hx,FX,hw]
    exact DFunLike.congr_fun eq r
  · have hn : ¬ ∃ j : R →ₐ[ℚ] L, ∀ z, b z = j z := by
      rintro ⟨j,hj⟩
      apply ha
      refine ⟨s.symm.toAlgHom.comp (j.comp u.symm.toAlgHom),fun z => ?_⟩
      change a z = s.symm (j (u.symm z))
      rw [← hj,hb,u.apply_symm_apply,s.symm_apply_apply]
    rw [polynomialValue,dite_eq_right hn,polynomialValue,dite_eq_right ha,map_zero]
end Q473Plus.Cad
