import s04_923_generic_box
import s04_923_ideal_lift
import s04_923_open_box_bound
import s04_923_fibre_glue

namespace Q473.CE74.FibreGlue923
open ChartEval923
open scoped Classical

theorem uniform_glued_bound {R F K ι : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field K] [Fintype ι]
    {σ : ι → Type*} [∀ i, Finite (σ i)]
    (m : ∀ i, MonomialOrder (σ i)) (I : ∀ i, Ideal (MvPolynomial (σ i) R))
    (hη : ∀ i, Module.Finite F (MvPolynomial (σ i) F ⧸ J (algebraMap R F) I i)) :
    ∃ a : R, a ≠ 0 ∧ ∀ b : R →+* K, b a ≠ 0 →
      ∀ S : Setoid (Σ i, U b I i), Finite (Quotient S) ∧
        Nat.card (Quotient S) ≤
          ∑ i, Module.finrank F (MvPolynomial (σ i) F ⧸ J (algebraMap R F) I i) := by
  have chart (i : ι) : ∃ a : R, a ≠ 0 ∧ ∀ b : R →+* K, b a ≠ 0 →
      Ring.KrullDimLE 0 (MvPolynomial (σ i) K ⧸ J b I i) ∧
      Module.finrank K (MvPolynomial (σ i) K ⧸ J b I i) ≤
        Module.finrank F (MvPolynomial (σ i) F ⧸ J (algebraMap R F) I i) := by
    letI : Module.Finite F (MvPolynomial (σ i) F ⧸ J (algebraMap R F) I i) := hη i
    obtain ⟨G, hg, _, hp, _, hc⟩ :=
      Q473.GenericBox923.generic_box (m i) (J (algebraMap R F) I i)
    obtain ⟨H, hh, he⟩ := ClearIdentities923.ideal_lift_degrees (m i) (I i) G
      (fun g h => (hg g h).1) (fun g h => (hg g h).2)
    have hp' : Q473.StandardBox923.pure (H.image (m i).degree) := by
      rw [he]
      exact hp
    obtain ⟨a, ha, hall⟩ := Standard923.open_box_bound (K := K) (m i) (I i) H
      (fun q h => (hh q h).1) (fun q h => (hh q h).2) hp'
    refine ⟨a, ha, ?_⟩
    intro b hb
    obtain ⟨_, hd, hl⟩ := hall b hb
    rw [he, hc] at hl
    exact ⟨hd, hl⟩
  choose a ha hall using chart
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr (fun i _ => ha i), ?_⟩
  intro b hb S
  rw [map_prod] at hb
  have hi (i : ι) := hall i b (Finset.prod_ne_zero_iff.mp hb i (Finset.mem_univ i))
  obtain ⟨hf, hn⟩ := glued_bound b I (fun i => (hi i).1) S
  exact ⟨hf, hn.trans (Finset.sum_le_sum fun i _ => (hi i).2)⟩

end Q473.CE74.FibreGlue923
