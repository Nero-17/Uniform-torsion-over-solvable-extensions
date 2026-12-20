import TowerCad20Projective

namespace Q473Plus.Cad
open MvPolynomial

/-- The same equation from PointsNotDense cuts out a proper closed
subscheme on the cone and gives a nonzero rational function on every
nonempty standard chart. -/
theorem cad2856_proper_equation {k ι : Type} [Field k]
    (I : Ideal (MvPolynomial ι k)) [I.IsPrime]
    (nd : ∃ (G : MvPolynomial ι k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ I ∧
      ∀ v : ι → k, (v ≠ 0 ∧ ∀ f ∈ I, aeval v f = 0) → aeval v G = 0) :
    ∃ (G : MvPolynomial ι k) (e : ℕ), G.IsHomogeneous e ∧
      I < I ⊔ Ideal.span ({G} : Set (MvPolynomial ι k)) ∧
      (∀ v : ι → k, v ≠ 0 → (∀ f ∈ I, aeval v f = 0) →
        ∀ f ∈ I ⊔ Ideal.span ({G} : Set (MvPolynomial ι k)), aeval v f = 0) ∧
      ∀ i : ι, X i ∉ I →
        algebraMap (MvPolynomial ι k ⧸ I)
          (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I G) /
        (algebraMap (MvPolynomial ι k ⧸ I)
          (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I (X i))) ^ e ≠ 0 := by
  obtain ⟨G, e, hdeg, hG, hvan⟩ := nd
  refine ⟨G, e, hdeg, lt_of_le_not_ge le_sup_left ?_, ?_,
    fun i hi => projective_ratio_ne_zero I G i e hG hi⟩
  · intro hle
    exact hG ((le_trans le_sup_right hle) (Ideal.subset_span (Set.mem_singleton G)))
  · intro v hv heq
    have hle : I ⊔ Ideal.span ({G} : Set (MvPolynomial ι k)) ≤
        RingHom.ker (aeval v).toRingHom := by
      refine sup_le (fun f hf => heq f hf) (Ideal.span_le.mpr ?_)
      intro f hf
      obtain rfl := Set.mem_singleton_iff.mp hf
      exact hvan v ⟨hv, heq⟩
    exact fun f hf => hle hf

end Q473Plus.Cad
