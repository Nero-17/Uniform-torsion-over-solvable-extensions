import s04_923_1_CommonOpen
import s04_923_standard_span
import s04_923_standard_box

namespace Q473.CE74.Standard923
open MvPolynomial Q473Plus.Effect.FiniteProof.Chart923
open scoped MonomialOrder Classical

theorem specialize_lm {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Finite σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) (G : Finset (MvPolynomial σ R))
    (hI : ∀ f ∈ G, f ∈ I) (hne : ∀ f ∈ G, f ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ b : R →+* K, b a ≠ 0 →
      (∀ f ∈ G, m.degree (MvPolynomial.map b f) = m.degree f) ∧
      standard m (Ideal.map (MvPolynomial.map b) I) ⊆
        Q473.StandardBox923.standard (G.image m.degree) := by
  obtain ⟨a, ha, hall⟩ := leadingPreserved (K := K) G id m.degree (fun _ => (1 : R))
    (fun _ _ => one_ne_zero)
    (fun f hf => m.coeff_degree_ne_zero_iff.mpr (hne f hf))
    (fun d e => d ≺[m] e) (fun _ _ _ h => m.coeff_eq_zero_of_lt h)
  refine ⟨a, ha, ?_⟩
  intro b hb
  have good (f) (hf : f ∈ G) :
      MvPolynomial.map b f ≠ 0 ∧ m.degree (MvPolynomial.map b f) = m.degree f := by
    obtain ⟨_, hc, ht⟩ := hall b hb f hf
    have hn : MvPolynomial.map b f ≠ 0 := by
      intro he
      apply hc
      change (MvPolynomial.map b f).coeff (m.degree f) = 0
      rw [he] <;> rfl
    refine ⟨hn, m.toSyn.injective (le_antisymm ?_ (m.le_degree (mem_support_iff.mpr hc)))⟩
    exact le_of_not_gt fun h => (m.coeff_degree_ne_zero_iff.mpr hn) (ht _ h)
  refine ⟨fun f hf => (good f hf).2, ?_⟩
  intro d hd
  rintro ⟨e, he, hed⟩
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  apply hd
  unfold initial
  apply mem_ideal_span_monomial_image.mpr
  intro k hk
  have hkd : k = d := Finset.mem_singleton.mp (support_monomial_subset hk)
  subst k
  exact ⟨m.degree f, ⟨MvPolynomial.map b f,
    ⟨Ideal.mem_map_of_mem _ (hI f hf), (good f hf).1⟩, (good f hf).2⟩, hed⟩

end Q473.CE74.Standard923
