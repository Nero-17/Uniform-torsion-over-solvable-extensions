import Join05
import ChartGenerators
import GermJoin04
import ChartQuotient

open AlgebraicGeometry

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem finite06 {X : Scheme.{0}} (I : X.IdealSheafData)
    (N : ℕ) (hN : 0 < N) {ι : Type*} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1)
    {R : ι → Type*} [∀ j, CommRing (R j)]
    (q : ∀ j, R j →+* Γ(X, (U j).1)) (surj : ∀ j, Function.Surjective (q j))
    (K : ∀ j, Ideal (R j)) (h : ∀ j, R j)
    (image : ∀ j, I.ideal (U j) = Ideal.map (q j) (K j))
    (colon : ∀ j, {z : R j | h j * z ∈ RingHom.ker (q j)} =
      (RingHom.ker (q j) : Set (R j)))
    (g : ∀ j, Finset (R j))
    (gen : ∀ j, Ideal.span (↑(g j) : Set (R j)) = K j ^ (2 * N))
    (forward : ∀ j, ∀ a ∈ g j, a ∈ Ideal.span {h j} ⊔ RingHom.ker (q j))
    (backward : ∀ j, h j ∈ K j ^ (2 * N) ⊔ RingHom.ker (q j))
    (x : X) (V : X.affineOpens) (hv : x ∈ V.1) :
    ∃ a : X.presheaf.stalk x,
      Ideal.map (X.presheaf.germ V.1 x hv).hom (I.ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk x => a * t) := by
  classical
  refine join05 I N hN U cover q surj K h image colon ?_ x V hv
  intro j
  apply (chart_power_sup_iff_generators (RingHom.ker (q j)) (K j)
    (Ideal.span {h j}) (2 * N) (g j) {h j} (gen j) (by simp)).mpr
  exact ⟨forward j, by simpa using backward j⟩

/-- A lift chosen in the actual power needs no reverse membership test. -/
theorem finite06_noether {ι : Type*} {R : ι → Type*} [∀ j, CommRing (R j)]
    [∀ j, IsNoetherianRing (R j)] (K J : ∀ j, Ideal (R j)) (N : ℕ)
    (h : ∀ j, ↥(K j ^ (2 * N) : Ideal (R j))) :
    ∃ g : ∀ j, Finset (R j),
      (∀ j, Ideal.span (↑(g j) : Set (R j)) = K j ^ (2 * N)) ∧
      ((∀ j, K j ^ (2 * N) ⊔ J j = Ideal.span {(h j).val} ⊔ J j) ↔
        ∀ j, ∀ a ∈ g j, a ∈ Ideal.span {(h j).val} ⊔ J j) := by
  classical
  have fg : ∀ j, ∃ s : Finset (R j), Ideal.span (↑s : Set (R j)) = K j ^ (2 * N) :=
    fun j => (K j ^ (2 * N) : Ideal (R j)).fg_of_isNoetherianRing
  choose g gen using fg
  refine ⟨g, gen, ?_⟩
  constructor
  · intro e j a ha
    rw [← e j]
    apply (show K j ^ (2 * N) ≤ K j ^ (2 * N) ⊔ J j from le_sup_left)
    refine le_trans (gen j).ge ?_
    exact Ideal.subset_span ha
  · intro test j
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      refine le_trans (gen j).ge ?_
      exact Ideal.span_le.mpr (fun a ha => test j a ha)
    · refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right
      exact (show K j ^ (2 * N) ≤ K j ^ (2 * N) ⊔ J j from le_sup_left) (h j).property

end Cartier473

