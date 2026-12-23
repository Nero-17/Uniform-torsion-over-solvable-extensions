import Q473Plus.Lie.Extension

namespace Q473.CE74.DerivedExtend2225
open LieAlgebra Q473Plus.Lie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem derived_extend {K E J L : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype J] [DecidableEq J] [LieRing L] [LieAlgebra K L]
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (N : ℕ) (v : J → K) (hv : v ≠ 0)
    (van : ∀ x ∈ derivedSeries K L N, (ρ x).mulVec v = 0) :
    (algebraMap K E) ∘ v ≠ 0 ∧
    ∃ S : LieSubalgebra E (Matrix J J E),
      S.toSubmodule = Submodule.span E (Set.range fun x => (ρ x).map (algebraMap K E)) ∧
      ∀ y ∈ derivedSeries E S N, y.val.mulVec ((algebraMap K E) ∘ v) = 0 := by
  let j := algebraMap K E
  constructor
  · intro he
    apply hv
    funext i
    apply (algebraMap K E).injective
    exact (show j (v i) = 0 from congrFun he i).trans (map_zero j).symm
  let f : L → Matrix J J E := fun x => (ρ x).map j
  let b := (ad K L).toLinearMap
  let B := (ad E (Matrix J J E)).toLinearMap
  have rep (x y : L) : B (f x) (f y) = f (b x y) := by
    change j.mapMatrix (ρ x) * j.mapMatrix (ρ y) - j.mapMatrix (ρ y) * j.mapMatrix (ρ x) =
      j.mapMatrix (ρ ⁅x,y⁆)
    rw [ρ.map_lie]
    change _ = j.mapMatrix (ρ x * ρ y - ρ y * ρ x)
    rw [map_sub, map_mul, map_mul]
  let W := Submodule.span E (Set.range f)
  have transfer (n : ℕ) : layer B W n ≤
      Submodule.span E (f '' (layer b ⊤ n : Set L)) := by
    simpa only [Submodule.top_coe, Set.image_univ, W] using
      (layer_extension b B f rep ⊤ n)
  have closed (x y : Matrix J J E) (hx : x ∈ W) (hy : y ∈ W) : ⁅x,y⁆ ∈ W := by
    have h : B x y ∈ layer B W 1 := by
      rw [layer]
      exact Submodule.subset_span ⟨x,hx,y,hy,rfl⟩
    exact (Submodule.span_mono (Set.image_subset_range f _)) (transfer 1 h)
  let S : LieSubalgebra E (Matrix J J E) :=
    { W with lie_mem' := fun {x y} hx hy => closed x y hx hy }
  refine ⟨S, rfl, ?_⟩
  have inc (n : ℕ) : (derivedSeries E S n).toSubmodule ≤
      (layer B W n).comap S.toSubmodule.subtype := by
    induction n with
    | zero => exact fun x _ => x.property
    | succ n ih =>
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      change B x.val y.val ∈ layer B W (n+1)
      rw [layer]
      exact Submodule.subset_span ⟨x.val,ih hx,y.val,ih hy,rfl⟩
  have base (n : ℕ) : layer b ⊤ n ≤ (derivedSeriesOfIdeal K L n ⊤).toSubmodule := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [layer, derivedSeriesOfIdeal_succ]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact LieSubmodule.lie_mem_lie (ih hx) (ih hy)
  have kill (A : Matrix J J E) (h : A ∈ Submodule.span E (f '' (layer b ⊤ N : Set L))) :
      A.mulVec (j ∘ v) = 0 := by
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,hx,rfl⟩ := hz
      funext i
      have he := congrArg j (congrFun (van x (base N hx)) i)
      simpa only [f, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
        Function.comp_apply, Pi.zero_apply, map_zero] using he
    | zero => rw [Matrix.zero_mulVec]
    | add a b _ _ ha hb => rw [Matrix.add_mulVec,ha,hb,add_zero]
    | smul c a _ ha => rw [Matrix.smul_mulVec,ha,smul_zero]
  exact fun y hy => kill y.val (transfer N (inc N hy))

end Q473.CE74.DerivedExtend2225
