import Mathlib

namespace Q473.CE74.GenericInitial
open MvPolynomial

variable {σ K : Type*} [Finite σ] [Field K]

noncomputable def lm (m : MonomialOrder σ) (p : MvPolynomial σ K) :
    MvPolynomial σ K := monomial (m.degree p) 1

theorem finite_initial (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    ∃ G : Finset (MvPolynomial σ K),
      (∀ p ∈ G, p ∈ I ∧ p ≠ 0) ∧
      Ideal.span (lm m '' (G : Set (MvPolynomial σ K))) =
        Ideal.span (lm m '' {p : MvPolynomial σ K | p ∈ I ∧ p ≠ 0}) ∧
      (∀ p ∈ I, p ≠ 0 → lm m p ∈ Ideal.span (lm m '' (G : Set (MvPolynomial σ K)))) ∧
      (I = ⊥ → G = ∅) := by
  classical
  let A := {p : MvPolynomial σ K | p ∈ I ∧ p ≠ 0}
  let B := lm m '' A
  have hfg : (Submodule.span (MvPolynomial σ K) B).FG :=
    IsNoetherian.noetherian _
  obtain ⟨T, hTB, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial σ K) B).mp hfg
  have hpre : ∀ t : ↥T, ∃ p ∈ A, lm m p = t.val := fun t => hTB t.property
  choose g hg hgm using hpre
  let G : Finset (MvPolynomial σ K) := Finset.univ.image g
  have hG : ∀ p ∈ G, p ∈ I ∧ p ≠ 0 := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (show p ∈ Finset.univ.image g from hp)
    exact hg t
  have hset : lm m '' (G : Set (MvPolynomial σ K)) = (T : Set (MvPolynomial σ K)) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (show p ∈ Finset.univ.image g from hp)
      rw [hgm t]
      exact t.property
    · intro hq
      let t : ↥T := ⟨q,hq⟩
      exact ⟨g t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, hgm t⟩
  have he : Ideal.span (lm m '' (G : Set (MvPolynomial σ K))) = Ideal.span B := by
    rw [hset]
    exact hspan.symm
  refine ⟨G, hG, he, ?_, ?_⟩
  · intro p hp hn
    rw [he]
    exact Ideal.subset_span ⟨p, ⟨hp, hn⟩, rfl⟩
  · intro hi
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h, hn⟩ := hG p hp
    rw [hi] at h
    exact hn (by simpa using h)

end Q473.CE74.GenericInitial
