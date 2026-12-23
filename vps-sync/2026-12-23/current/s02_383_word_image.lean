import Mathlib
namespace Q473Plus.Recursion383
open Filter Topology
open scoped commutatorElement
variable {G M T : Type*} [Group G] [AddCommGroup M]

inductive Word (comm : T → M) (prod : M → M → M) : M → Prop
  | one : Word comm prod 0
  | gen (t : T) : Word comm prod (comm t)
  | inv {x} : Word comm prod x → Word comm prod (-x)
  | mul {x y} : Word comm prod x → Word comm prod y → Word comm prod (prod x y)

variable (H : Subgroup G) (log : G → M) (prod : M → M → M)

def commLog (t : H × H) : M := log ⁅(t.1 : G), (t.2 : G)⁆

theorem comm_sub : (⁅H,H⁆ : Subgroup G) ≤ H := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)

theorem finite_image (one : log 1 = 0)
    (inv : ∀ x ∈ H, log x⁻¹ = -log x)
    (mul : ∀ x ∈ H, ∀ y ∈ H, log (x*y) = prod (log x) (log y)) :
    log '' (↑(⁅H,H⁆ : Subgroup G) : Set G) = {z | Word (commLog H log) prod z} := by
  let W : Subgroup G := {
    carrier := {x | x ∈ H ∧ Word (commLog H log) prod (log x)}
    one_mem' := ⟨H.one_mem, by rw [one]; exact Word.one⟩
    inv_mem' := by
      intro x hx
      exact ⟨H.inv_mem hx.1, by rw [inv x hx.1]; exact Word.inv hx.2⟩
    mul_mem' := by
      intro x y hx hy
      exact ⟨H.mul_mem hx.1 hy.1, by rw [mul x hx.1 y hy.1]; exact Word.mul hx.2 hy.2⟩ }
  have hw : (⁅H,H⁆ : Subgroup G) ≤ W := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact ⟨comm_sub H (Subgroup.commutator_mem_commutator hx hy),
      Word.gen (comm := commLog H log) (⟨x,hx⟩, ⟨y,hy⟩)⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (hw hx).2
  · intro z hz
    change Word (commLog H log) prod z at hz
    induction hz with
    | one => exact ⟨1, (⁅H,H⁆ : Subgroup G).one_mem, one⟩
    | gen t => exact ⟨_, Subgroup.commutator_mem_commutator t.1.property t.2.property, rfl⟩
    | inv _ ih =>
      obtain ⟨x,hx,rfl⟩ := ih
      exact ⟨x⁻¹, (⁅H,H⁆ : Subgroup G).inv_mem hx, inv x (comm_sub H hx)⟩
    | mul _ _ ih ik =>
      obtain ⟨x,hx,rfl⟩ := ih
      obtain ⟨y,hy,rfl⟩ := ik
      exact ⟨x*y, (⁅H,H⁆ : Subgroup G).mul_mem hx hy, mul x (comm_sub H hx) y (comm_sub H hy)⟩

theorem closed_image [TopologicalSpace G] [TopologicalSpace M] [T2Space M]
    (hc : IsCompact (H : Set G)) (hh : IsClosed (H : Set G))
    (cont : ContinuousOn log (H : Set G)) (one : log 1 = 0)
    (inv : ∀ x ∈ H, log x⁻¹ = -log x)
    (mul : ∀ x ∈ H, ∀ y ∈ H, log (x*y) = prod (log x) (log y)) :
    log '' closure (↑(⁅H,H⁆ : Subgroup G) : Set G) =
      closure {z | Word (commLog H log) prod z} := by
  rw [← finite_image H log prod one inv mul]
  let S : Set G := (⁅H,H⁆ : Subgroup G)
  have sub : S ⊆ H := comm_sub H
  have cls : closure S ⊆ H := closure_minimal sub hh
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    haveI : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    have ht : Tendsto log (𝓝[S] x) (𝓝 (log x)) :=
      (cont x (cls hx)).mono sub
    exact mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun y hy =>
      Set.mem_image_of_mem log hy)
  · exact closure_minimal (Set.image_mono subset_closure)
      ((hc.of_isClosed_subset isClosed_closure cls).image_of_continuousOn
        (cont.mono cls)).isClosed

end Q473Plus.Recursion383
