import s11_b2925_1_conditional
import Q473Plus.CompactGenerators
import Q473Plus.Cad.OpenImages

open Set Q473Plus.Cad
namespace Q473.CE74.FiniteActions2925
attribute [local instance] permTopology permDiscrete

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem sheetsContinuous (H : Subgroup G) (ho : IsOpen (H : Set G))
    {n : ℕ} (e : (G ⧸ H) ≃ Fin n) : Continuous (numberedSheets H e) := by
  classical
  have fiber (i j : Fin n) : IsOpen {x : G | numberedSheets H e x i = j} := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e.symm i)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (e.symm j)
    have eq : {x : G | numberedSheets H e x i = j} =
        (fun x : G => (x * a)⁻¹ * b) ⁻¹' (H : Set G) := by
      ext x
      change e (x • e.symm i) = j ↔ (x * a)⁻¹ * b ∈ H
      rw [e.apply_eq_iff_eq_symm_apply, ← ha, ← hb]
      exact QuotientGroup.eq
    rw [eq]
    exact ho.preimage (by fun_prop)
  apply continuous_def.mpr
  intro V _
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨⋂ i, {y : G | numberedSheets H e y i = numberedSheets H e x i}, ?_,
    isOpen_iInter_of_finite (fun i => fiber i _), mem_iInter.mpr fun i => rfl⟩
  intro y hy
  have heq : numberedSheets H e y = numberedSheets H e x :=
    Equiv.ext fun i => mem_iInter.mp hy i
  exact show numberedSheets H e y ∈ V from heq.symm ▸ (show numberedSheets H e x ∈ V from hx)

theorem bounded [CompactSpace G] (S : Finset G)
    (gen : Dense (Subgroup.closure (S : Set G) : Set G)) (N : ℕ) :
    {H : Subgroup G | IsOpen (H : Set G) ∧ H.index ≤ N}.Finite := by
  classical
  have inj : Function.Injective (fun H : Subgroup G => (H : Set G)) :=
    fun _ _ h => SetLike.coe_injective h
  apply ((finite_stabilizers S gen N).preimage inj.injOn).subset
  rintro H ⟨ho,hN⟩
  let V := fun g : G => {x : G | g⁻¹ * x ∈ H}
  have hv (g : G) : IsOpen (V g) :=
    ho.preimage (show Continuous (fun x : G => g⁻¹ * x) by fun_prop)
  have cov : (univ : Set G) ⊆ ⋃ g, V g := by
    intro x _
    exact mem_iUnion.mpr ⟨x, show x⁻¹ * x ∈ H by simp⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover V hv cov
  have surj : Function.Surjective (fun t : T => (QuotientGroup.mk t.val : G ⧸ H)) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨g,hg⟩ := mem_iUnion.mp (hT (mem_univ x))
    obtain ⟨ht,hx⟩ := mem_iUnion.mp hg
    exact ⟨⟨g,ht⟩, QuotientGroup.eq.mpr hx⟩
  letI : Finite (G ⧸ H) := Finite.of_surjective _ surj
  let e : (G ⧸ H) ≃ Fin H.index := Finite.equivFinOfCardEq rfl
  refine ⟨H.index,hN,⟨numberedSheets H e,sheetsContinuous H ho e⟩,
    e (QuotientGroup.mk 1),?_⟩
  ext x
  exact (numberedSheets_fix H e x).symm

theorem s11_b2925_1 {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (Γ : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) [CompactSpace Γ] (N : ℕ) :
    {H : Subgroup Γ | IsOpen (H : Set Γ) ∧ H.index ≤ N}.Finite := by
  obtain ⟨S,hS⟩ := Q473Plus.compact_generators Γ
  exact bounded S hS N

theorem piece_images {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {Z : Type*} (Γ : Z → Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
    [∀ z, CompactSpace (Γ z)] (N : Z → ℕ) (z : Z) :
    {H : Subgroup (Γ z) | IsOpen (H : Set (Γ z)) ∧ H.index ≤ N z}.Finite :=
  s11_b2925_1 (Γ z) (N z)

end Q473.CE74.FiniteActions2925
