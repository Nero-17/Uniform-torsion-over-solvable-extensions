import Q473Plus.Effect.AllCoordinates
import Mathlib.RingTheory.MvPolynomial.Homogeneous
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K F I : Type} [Field K] [Field F] {d : ℕ}

theorem homogeneous_ratio_zero (r : K →+* F) (u : I → F) (j : I) (hj : u j ≠ 0)
    {p : MvPolynomial I K} (hp : p.IsHomogeneous d) :
    p.eval₂ r (fun i => u i / u j) = 0 ↔ p.eval₂ r u = 0 := by
  have e : (fun i => u i / u j) = (u j)⁻¹ • u := by
    ext i
    simp [div_eq_mul_inv, mul_comm]
  rw [e, ← eval_map, ← eval_map, (hp.map r).eval_smul]
  simp [hj]

theorem homogeneous_chart_zero (r : K →+* F) (u v : I → F) (j : I) (hj : u j ≠ 0)
    (hv : ∀ i, v i = u i / u j) (E : List (MvPolynomial I K))
    (he : ∀ p ∈ E, ∃ a, p.IsHomogeneous a) :
    (∀ p ∈ E, p.eval₂ r v = 0) ↔ ∀ p ∈ E, p.eval₂ r u = 0 := by
  rw [show v = (fun i => u i / u j) from funext hv]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro h
  obtain ⟨a,ha⟩ := he p h
  exact homogeneous_ratio_zero r u j hj ha
end Q473Plus.Effect.Payload

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K F I : Type} [Field K] [Field F] {X : Scheme.{0}} [IsIntegral X]
    {n m : ℕ}

theorem coordinates_scalar (g : X ⟶ projective I) (x : Spec (CommRingCat.of F) ⟶ X)
    (k : live g) (hk : ⊤ ≤ x ⁻¹ᵁ projectiveOpen g k) (u : I → F)
    (hu : hasCoordinates (x ≫ g) u) :
    u k.val ≠ 0 ∧ ∀ i, u i = u k.val * chartScalar x hk (allRatio g i k) := by
  have h : ⊤ ≤ (Spec.map (CommRingCat.ofHom (RingHom.id F)) ≫ x ≫ g) ⁻¹ᵁ coordOpen k.val :=
    fun z _ => hk (show (Spec.map (CommRingCat.ofHom (RingHom.id F))) z ∈
      (⊤ : (Spec (CommRingCat.of F)).Opens) from trivial)
  have eq (i : I) : u i = u k.val * chartScalar x hk (allRatio g i k) := by
    have a := hu.2 (RingHom.id F) k.val i h
    have b := (all_coordinates g x k hk).2 (RingHom.id F) k.val i h
    simp only [RingHom.id_apply, all_ratio_self] at a b
    have one : chartScalar x hk 1 = 1 := by simp [chartScalar]
    rw [one, one_mul] at b
    rw [b] at a
    exact a.symm
  refine ⟨?_,eq⟩
  intro hz
  have bad : Ideal.span (Set.range u) ≤ (⊥ : Ideal F) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [eq i,hz,zero_mul]
    exact Submodule.zero_mem _
  rw [hu.1] at bad
  exact top_ne_bot (le_antisymm bad bot_le)

theorem chart_word_zero (r : K →+* F) (g : X ⟶ projective I)
    (x : Spec (CommRingCat.of F) ⟶ X) (k : live g) (hk : ⊤ ≤ x ⁻¹ᵁ projectiveOpen g k)
    (e : Fin n ≃ I) (u : Fin n → F) (hu : hasCoordinates (x ≫ g) (u ∘ e.symm))
    (C : (Fin m → Fin n) → K) :
    (∑ w, r (C w) * ∏ a, u (w a)) = 0 ↔
      (∑ w, r (C w) * ∏ a, chartScalar x hk (allRatio g (e (w a)) k)) = 0 := by
  obtain ⟨hn,he⟩ := coordinates_scalar g x k hk _ hu
  have eq (i : Fin n) : u i = (u ∘ e.symm) k.val * chartScalar x hk (allRatio g (e i) k) := by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he (e i)
  conv_lhs =>
    lhs
    arg 2
    ext w
    rhs
    arg 2
    ext a
    rw [eq]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_left_comm (r (C _)) (((u ∘ e.symm) k.val) ^ m)]
  rw [← Finset.mul_sum]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero m hn))
end Q473Plus.Effect.Payload
