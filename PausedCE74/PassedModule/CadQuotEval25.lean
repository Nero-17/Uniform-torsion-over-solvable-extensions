import Mathlib

namespace Q473Plus.Cad

variable {K L P G : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing P] [Algebra K P] [Group G]

def quotientInvariants25 (I : Ideal P)
    (act : G → (P ⧸ I) ≃ₐ[K] (P ⧸ I)) : Subalgebra K (P ⧸ I) where
  carrier := {a | ∀ g, act g a = a}
  zero_mem' := fun g => map_zero (act g)
  one_mem' := fun g => map_one (act g)
  add_mem' := by
    intro a b ha hb g
    rw [map_add, ha g, hb g]
  mul_mem' := by
    intro a b ha hb g
    rw [map_mul, ha g, hb g]
  algebraMap_mem' := fun c g => (act g).commutes c

noncomputable def quotientInvariantEval25 (I : Ideal P)
    (act : G → (P ⧸ I) ≃ₐ[K] (P ⧸ I))
    (x : P →ₐ[K] L) (hx : ∀ z ∈ I, x z = 0) :
    quotientInvariants25 I act →ₐ[K] L :=
  (Ideal.Quotient.liftₐ I x hx).comp (quotientInvariants25 I act).val

theorem quotientInvariantEval25_fixed (I : Ideal P)
    (act : G → (P ⧸ I) ≃ₐ[K] (P ⧸ I))
    (x : P →ₐ[K] L) (hx : ∀ z ∈ I, x z = 0)
    (χ : (L ≃ₐ[K] L) →* G)
    (compat : ∀ σ : L ≃ₐ[K] L, ∀ z : P,
      σ (x z) = Ideal.Quotient.liftₐ I x hx (act (χ σ) (Ideal.Quotient.mk I z))) :
    ∀ σ : L ≃ₐ[K] L, ∀ a : quotientInvariants25 I act,
      σ (quotientInvariantEval25 I act x hx a) = quotientInvariantEval25 I act x hx a := by
  intro σ a
  let q := Ideal.Quotient.liftₐ I x hx
  have h : ∀ b : P ⧸ I, σ (q b) = q (act (χ σ) b) := by
    intro b
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact compat σ z
  change σ (q a.val) = q a.val
  have ha : ∀ g, act g a.val = a.val := a.property
  rw [h, ha]

theorem quotientInvariantEval25_chart {B : Type*} [CommRing B] [Algebra K B]
    (I : Ideal P) (act : G → (P ⧸ I) ≃ₐ[K] (P ⧸ I))
    (x : P →ₐ[K] L) (hx : ∀ z ∈ I, x z = 0)
    (χ : (L ≃ₐ[K] L) →* G)
    (compat : ∀ σ : L ≃ₐ[K] L, ∀ z : P,
      σ (x z) = Ideal.Quotient.liftₐ I x hx (act (χ σ) (Ideal.Quotient.mk I z)))
    (pullback : B →ₐ[K] quotientInvariants25 I act) :
    ∀ σ : L ≃ₐ[K] L, ∀ b : B,
      σ (((quotientInvariantEval25 I act x hx).comp pullback) b) =
        ((quotientInvariantEval25 I act x hx).comp pullback) b :=
  fun σ b => quotientInvariantEval25_fixed I act x hx χ compat σ (pullback b)

end Q473Plus.Cad
