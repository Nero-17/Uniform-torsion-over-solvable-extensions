import CadPeriodTower

open Set Filter Topology UniformBombieriLang.BirationalTypes
namespace Q473Plus.Cad
open Q473Plus.Volume

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  {G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])} {D : Subgroup G}
  {k P : Type} [Field k] [CharZero k] [Field P] [Algebra k P]
  {σ : D →* (P ≃ₐ[k] P)} [CompactSpace D]

theorem PeriodComparison.cad06_selected_tail (h : PeriodComparison D σ)
    (H : Subgroup D) (hc : IsClosed (H : Set D)) (hi : H.index = 0) :
    Tendsto (fun j => (periodLevel H j).index) atTop atTop ∧
    ∃ j : ℕ, ∃ v : ℝ, 0 < v ∧ ∃ W : IntermediateField k P,
      W.FG ∧ W ≠ ⊥ ∧ PluricanonicalGrowth k W v ∧ GeneralType k W ∧
      (∀ g ∈ (periodReduction D j).ker, ∀ x ∈ W, σ g x = x) ∧
      ∀ m ≥ j, ∀ g ∈ periodLevel H m, ∀ x ∈ W, σ g x = x := by
  classical
  let π := periodReduction D
  let T (j : ℕ) := (H.map (π j)).comap (π j)
  have hm : Antitone fun j => (π j).ker := fun _ _ h _ hx => reduceAt_anti G h hx
  have lower {i j : ℕ} (h : i ≤ j) {x y : D} (e : π j x = π j y) :
      π i x = π i y := by
    have a : x⁻¹ * y ∈ (π j).ker := by
      change π j (x⁻¹ * y) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
    have b : π i (x⁻¹ * y) = 1 := hm h a
    rwa [map_mul, map_inv, inv_mul_eq_one] at b
  have anti : Antitone T := by
    intro i j h x hx
    obtain ⟨y, hy, e⟩ := (show π j x ∈ H.map (π j) from hx)
    exact ⟨y, hy, lower h e⟩
  have lim : ∀ x : D, (∀ j, x ∈ T j) → x ∈ H := by
    intro x hx
    have mem : x ∈ ⋂ j, (periodLevel H j : Set D) := Set.mem_iInter.mpr hx
    rwa [period_inter H hc] at mem
  haveI fin : ∀ j, (T j).FiniteIndex := by
    intro j
    unfold T
    infer_instance
  have grow : Tendsto (fun j => (T j).index) atTop atTop := by
    have surj : Function.Surjective (⊤ : Subgroup D).subtype :=
      fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
    haveI : ∀ j, ((T j).comap (⊤ : Subgroup D).subtype).FiniteIndex := by
      intro j
      unfold T
      infer_instance
    have h := geometric_index_growth ⊤ H (fun x => ⟨1, H.one_mem, Subgroup.mem_top _⟩)
      hi T anti lim
    exact h.congr' (Eventually.of_forall fun j => Subgroup.index_comap_of_surjective (T j) surj)
  obtain ⟨j, v, pos, W, fg, ne, sec, fixedH, fixedKer⟩ :=
    (h.cad06_geometric H hc hi).positive (period_open H) anti grow
  have gt := (sec.toSections.sections pos).general ((IntermediateField.fg_top_iff).mpr
    (IntermediateField.essFiniteType_iff.mpr fg))
  refine ⟨grow, j, v, pos, W, fg, ne, sec, gt, fixedKer, ?_⟩
  intro m hmj g hg x hx
  obtain ⟨y, hy, eq⟩ := (show π j g ∈ H.map (π j) from anti hmj hg)
  have mem : y⁻¹ * g ∈ (π j).ker := by
    change π j (y⁻¹ * g) = 1
    rw [map_mul, map_inv, eq, inv_mul_cancel]
  have fix := fixedKer _ mem x hx
  calc
    σ g x = σ (y * (y⁻¹ * g)) x := by rw [mul_inv_cancel_left]
    _ = σ y (σ (y⁻¹ * g) x) := by rw [map_mul]; rfl
    _ = x := by rw [fix, fixedH y hy x hx]

end Q473Plus.Cad
