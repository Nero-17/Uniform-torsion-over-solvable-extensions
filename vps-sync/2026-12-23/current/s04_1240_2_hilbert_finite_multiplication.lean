import s04_1240_2_hilbert_kernel_translation
import s04_1240_2_hilbert_ops_torsion_points
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.LocalLaws1240.Torsion

variable {A S : Scheme.{0}} {p : A ⟶ S} (G : Ops p) (N : ℕ)

theorem finite_etale_first
    (laws : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t)
    [IsFinite (pullback.snd (m G N) G.e)] [Etale (pullback.snd (m G N) G.e)] :
    IsFinite (pullback.fst (m G N) (m G N)) ∧
      Etale (pullback.fst (m G N) (m G N)) := by
  obtain ⟨e, he, _⟩ := Translation.kernelTranslation G laws N
  change e.hom ≫ pullback.fst p (pullback.snd (m G N) G.e) =
    pullback.fst (m G N) (m G N) at he
  rw [← he]
  exact ⟨inferInstance, inferInstance⟩

private theorem finite_from_self (f : A ⟶ A) [IsProper f]
    [IsFinite (pullback.fst f f)] : IsFinite f := by
  haveI : LocallyQuasiFinite f := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro y
    by_cases h : (f ⁻¹' {y}).Nonempty
    · obtain ⟨a, ha⟩ := h
      change f a = y at ha
      have hf := (pullback.fst f f).finite_preimage_singleton a
      apply (hf.image (pullback.snd f f)).subset
      intro b hb
      change f b = y at hb
      obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := f) (g := f) a b (ha.trans hb.symm)
      exact ⟨z, hz, hz'⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

theorem finite_multiplication [IsProper p]
    (laws : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t)
    [IsFinite (pullback.snd (m G N) G.e)] [Etale (pullback.snd (m G N) G.e)] :
    IsFinite (m G N) := by
  have mp : m G N ≫ p = p :=
    (Q473Plus.Effect.Payload.HilbertGroup.multiplication G.M G.hM G.e G.he (2*N)).property
  haveI : IsProper (m G N ≫ p) := by rw [mp]; infer_instance
  haveI : IsProper (m G N) := IsProper.of_comp (m G N) p
  haveI : IsFinite (pullback.fst (m G N) (m G N)) := (finite_etale_first G N laws).1
  exact finite_from_self (m G N)

end Q473.LocalLaws1240.Torsion
