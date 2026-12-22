import Q473Plus.Effect.MonomialTerminal

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem span_of_step_relations (I : Ideal (MvPolynomial (Fin n) K))
    (S : Finset (MvPolynomial (Fin n) K ⧸ I))
    (one : (1 : MvPolynomial (Fin n) K ⧸ I) ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K ⧸ I)))
    (step : ∀ i, ∀ s ∈ S, s * Ideal.Quotient.mk I (MvPolynomial.X i) ∈
      Submodule.span K (S : Set (MvPolynomial (Fin n) K ⧸ I))) :
    Submodule.span K (S : Set (MvPolynomial (Fin n) K ⧸ I)) = ⊤ := by
  let V := Submodule.span K (S : Set (MvPolynomial (Fin n) K ⧸ I))
  have stable (i : Fin n) (u) (h : u ∈ V) : u * Ideal.Quotient.mk I (MvPolynomial.X i) ∈ V := by
    induction h using Submodule.span_induction with
    | mem s hs => exact step i s hs
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact V.add_mem hu hv
    | smul c u _ hu => rw [smul_mul_assoc]; exact V.smul_mem c hu
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h := V.smul_mem c one
    rw [← Algebra.algebraMap_eq_smul_one,IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
      (MvPolynomial (Fin n) K ⧸ I)] at h
    exact h
  | add f g hf hg => rw [map_add]; exact V.add_mem hf hg
  | mul_X f i hf => rw [map_mul]; exact stable i _ hf
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

