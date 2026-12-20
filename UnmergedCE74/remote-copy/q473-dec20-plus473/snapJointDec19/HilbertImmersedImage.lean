import HilbertMovingPivot
import HilbertPivotBoth
import HilbertPreimmersion
import HilbertLineRepresentative
namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 3000000

theorem immersedImage {K L : Type} [Field K] [Field L] [Algebra K L] {X P : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {m : ℕ} (U : X.OpenCover.{0}) (g : X ⟶ P)
    (hg : Mono (prod.lift p g)) [IsPreimmersion (prod.lift p g)]
    (chart : ∀ j : Fin m, Spec (.of (MvPolynomial {i : Fin m // i ≠ j} K)) ⟶ P)
    [∀ j, Mono (chart j)]
    (v : markedPoints p L → Fin m → L) (hv : ∀ x, ∃ i, v x i ≠ 0)
    (geom : ∀ x (j : Fin m), v x j ≠ 0 → pivotPoint K j (v x) ≫ chart j = x.val ≫ g)
    (support : ∀ (x : markedPoints p L) j (z : Fin m → L), pivotPoint K j z ≫ chart j = x.val ≫ g →
      v x j ≠ 0)
    {test : (Fin m → L) → Prop}
    (unit : ∀ x, test x → FirstUnit x)
    (meet : ∀ x, test x → ∀ j, x j ≠ 0 →
      Nonempty ↥(pullback (prod.lift p g)
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L))) (pivotPoint K j x ≫ chart j)))) :
    ∀ x, test x → ∃ y, (ofMovingPivot U g hg chart v hv geom).encode y = x := by
  classical
  let w := ofMovingPivot U g hg chart v hv geom
  have src (x) (hx : test x) : ∃ i, x i ≠ 0 := by
    obtain ⟨i,hi,_⟩ := unit x hx
    exact ⟨i, by rw [hi]; exact one_ne_zero⟩
  have eval (x) (hx : test x) :
      w.decode x = some (pivotPoint K (firstPivot x (src x hx)) x ≫ chart (firstPivot x (src x hx))) := by
    simp only [w, ofMovingPivot, dif_pos (src x hx)]
  refine w.image_firstUnit ?_ unit ?_ ?_
  · intro y i hi
    change v y i = 0
    change i < firstPivot (v y) (hv y) at hi
    unfold firstPivot at hi
    by_contra h
    exact (not_le_of_gt hi) (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
  · apply w.chartRecovery
    · intro x hx
      rw [eval x hx]
      rfl
    · intro x hx t ht
      rw [eval x hx] at ht
      cases Option.some.inj ht
      exact preimmersionFibreIso (prod.lift p g) _ (meet x hx _ (firstPivot_ne x (src x hx)))
  · intro x hx y hy
    rw [eval x hx] at hy
    let j := firstPivot x (src x hx)
    have e : pivotPoint K j x ≫ chart j = y.val ≫ g := Option.some.inj hy
    have hj := support y j x e
    exact (chartPoint_iff j (chart j) (v y) x hj (firstPivot_ne _ _)).mp
      ((geom y j hj).trans e.symm)
end Q473Plus.Effect.Payload.HilbertParameterCode

