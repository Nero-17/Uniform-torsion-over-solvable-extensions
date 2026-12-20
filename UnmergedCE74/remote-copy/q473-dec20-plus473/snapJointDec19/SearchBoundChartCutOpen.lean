import Q473Plus.Effect.ChartCutOpen
import SearchThresholdActual
import SearchBoundChartThresholdZero
namespace Q473Plus.Effect
open NumberField Height
variable {K S J X Ω : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] [TopologicalSpace X] [PreirreducibleSpace X]
    [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K] {a b c l r : ℕ}

open Payload AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 900000 in
theorem chart_cut_openDisc (basis : r = Module.finrank ℚ K)
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (table : (NumberField.discr K).natAbs ≤ traceDiscriminant M)
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ i, (H i).1 = (↑(h j) : S)⁻¹)
    (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (-1,a)) (ha : 0 < a)
    (T : J → S × (∀ j, A j)) (ht : ∀ j, T j ∈ tupleSpace A h t (b,-1))
    (units : ∀ j, IsUnit ((T j).2 j))
    (U : Fin l × (J × Fin l) → (Fin a → Fin (b+c) → Fin l) → K)
    (eq : ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, (H (w k u)).1) =
      s.1 * ((H i).1 * ((T j).1 * (H q).1 ^ c)^a))


    (sn : s ≠ 0) (i : J) {n : ℕ} (x : Fin n → A i)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Atlas.Formula K (Fin n))) (rel : relations x eqs)
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : Packet) (hp : realizesPair A H T α b c i x p.1) (out : Cut)
    (correct : returnLaw α (equations α gen eqs) p
      (absoluteCut (targetThreshold (b := b) (c := c) U M) (traceDiscriminant M)) out)
    {Y : Scheme.{0}} (π : Y ⟶ Spec (CommRingCat.of K))
    (j : Spec (CommRingCat.of (A i)) ⟶ Y) [IsOpenImmersion j]
    (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (A i)))) :
    let w := (s.2 i) * evaluateRing α (List.ofFn x) out.2
    IsOpen (patchOpen j w) ∧ (patchOpen j w).Nonempty ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ Y, y ≫ π = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∉ patchOpen j w := by
  intro w
  let cut := unpack A H T α gen b c i x full eqs rel p hp _ out correct
  have sn' : s.2 i ≠ 0 := by
    have hn : s.1 ≠ 0 := fun e => sn (tuple_injective A h t _ hs (Submodule.zero_mem _) e)
    obtain ⟨z,rfl⟩ := hs
    intro bad
    have bad' := congrArg (fun y : A i => (y : S)) bad
    change z.val * chartFactor h t (-1,(a : ℤ)) i = 0 at bad'
    exact (mul_ne_zero hn (by simp [chartFactor])) bad'
  have nz : w ≠ 0 := mul_ne_zero sn' cut.property.1
  refine ⟨patch_open j w,?_,?_⟩
  · exact ⟨_,(patch_value_iff j (A i).val w).mpr (fun h => nz (Subtype.ext h))⟩
  intro y hy mem
  have hy' : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [hy]; exact (Spec.map_id _).symm
  obtain ⟨v,_,hv⟩ := patch_factor π j base y hy' w mem
  change v (s.2 i * cut.val) ≠ 0 at hv
  rw [map_mul] at hv
  have bnd := cut.property.2 v (right_ne_zero_of_mul hv)
  exact (left_ne_zero_of_mul hv) (chart_threshold_zeroDisc (b := b) (c := c) basis M table A h t
    H hh pivot s hs ha T ht units U eq i v bnd)
end Q473Plus.Effect
