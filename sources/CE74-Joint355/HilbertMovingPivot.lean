import HilbertLineScheme

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L] {X P : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {m : ℕ}

noncomputable def firstPivot (v : Fin m → L) (h : ∃ i, v i ≠ 0) : Fin m := by
  classical
  exact (Finset.univ.filter (fun i => v i ≠ 0)).min'
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)

theorem firstPivot_ne (v : Fin m → L) (h : ∃ i, v i ≠ 0) :
    v (firstPivot v h) ≠ 0 := by
  classical
  unfold firstPivot
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun i : Fin m => v i ≠ 0))
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩))).2

theorem firstPivot_scale (v : Fin m → L) (h : ∃ i, v i ≠ 0) (t : L) (ht : t ≠ 0)
    (hs : ∃ i, v i * t ≠ 0) :
    firstPivot (fun i => v i * t) hs = firstPivot v h := by
  classical
  unfold firstPivot
  congr 1
  ext i
  simp [ht]

noncomputable def ofMovingPivot (U : X.OpenCover.{0}) (g : X ⟶ P)
    (hg : Mono (prod.lift p g))
    (chart : ∀ j : Fin m, Spec (.of (MvPolynomial {i : Fin m // i ≠ j} K)) ⟶ P)
    (v : markedPoints p L → Fin m → L) (hv : ∀ x, ∃ i, v x i ≠ 0)
    (geom : ∀ x (j : Fin m), v x j ≠ 0 → pivotPoint K j (v x) ≫ chart j = x.val ≫ g) :
    HilbertParameterCode U p L m := by
  classical
  refine {
    P := P
    g := g
    mono := hg
    homogeneous := v
    pivot := fun x => firstPivot (v x) (hv x)
    nonzero := fun x => firstPivot_ne _ _
    decode := fun z => if h : ∃ i, z i ≠ 0 then
      some (pivotPoint K (firstPivot z h) z ≫ chart (firstPivot z h)) else none
    evaluate := ?_ }
  intro x t ht
  have hs : ∃ i, v x i * t ≠ 0 := by
    obtain ⟨i, hi⟩ := hv x
    exact ⟨i, mul_ne_zero hi ht⟩
  rw [dif_pos hs, firstPivot_scale (v x) (hv x) t ht hs,
    pivotPoint_scale _ (v x) t ht, geom x _ (firstPivot_ne _ _)]

end Q473Plus.Effect.Payload.HilbertParameterCode
