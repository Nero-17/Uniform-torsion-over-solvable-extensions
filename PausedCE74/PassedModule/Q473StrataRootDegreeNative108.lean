import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem rootDegreeNative108 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (P : Polynomial K) (hp : P.Monic) (d : ℕ) (hd : P.natDegree ≤ d) :
    ¬ ∃ f : Fin (d + 1) → (Fin 1 → Ω), Function.Injective f ∧
      ∀ i, (P.map (algebraMap K Ω)).IsRoot (f i 0) := by
  classical
  rintro ⟨f, hf, hr⟩
  let Q := P.map (algebraMap K Ω)
  have hQ : Q ≠ 0 := (hp.map _).ne_zero
  let g := fun i => f i 0
  have hg : Function.Injective g := by
    intro i j hij
    apply hf
    funext x
    rw [Subsingleton.elim x (0 : Fin 1)]
    exact hij
  have hsub : Finset.univ.image g ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr (hr i))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at hc
  have hdeg : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
  exact Nat.not_succ_le_self d (hc.trans ((Multiset.toFinset_card_le Q.roots).trans
      ((Polynomial.card_roots' Q).trans (hdeg.trans hd))))
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
