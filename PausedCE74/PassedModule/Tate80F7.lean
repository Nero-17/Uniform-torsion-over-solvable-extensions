import Mathlib

namespace Q473Plus.Regular80F7
open scoped Classical

variable (k G : Type) [Field k] [Group G]

/-- The right regular action sends the basis vector at h to that at h * g. -/
noncomputable def right (g : G) : (G → k) →ₗ[k] (G → k) where
  toFun v x := v (x * g⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem right_one (v : G → k) : right k G 1 v = v := by
  funext x
  change v (x * (1 : G)⁻¹) = v x
  simp

theorem right_mul (g h : G) (v : G → k) :
    right k G h (right k G g v) = right k G (g * h) v := by
  funext x
  change v (x * h⁻¹ * g⁻¹) = v (x * (g * h)⁻¹)
  rw [mul_inv_rev, mul_assoc]

noncomputable def unitVector : G → k := fun x => if x = 1 then 1 else 0

theorem unit_stabilizer (g : G) :
    right k G g (unitVector k G) = unitVector k G ↔ g = 1 := by
  constructor
  · intro h
    by_contra hg
    have e := congrFun h g
    change unitVector k G (g * g⁻¹) = unitVector k G g at e
    simp [unitVector, hg] at e
  · rintro rfl
    exact right_one k G _

noncomputable def fixedSpace (g : G) : Submodule k (G → k) :=
  LinearMap.ker (right k G g - LinearMap.id)

theorem mem_fixed (g : G) (v : G → k) :
    v ∈ fixedSpace k G g ↔ right k G g v = v := by
  rw [fixedSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem fixed_proper (g : G) (hg : g ≠ 1) : fixedSpace k G g < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro h
  have hv : unitVector k G ∈ fixedSpace k G g := by rw [h]; exact Submodule.mem_top
  exact hg ((unit_stabilizer k G g).mp ((mem_fixed k G g _).mp hv))

def freeLocus : Set (G → k) := {v | ∀ g, right k G g v = v → g = 1}

theorem free_eq_compl :
    freeLocus k G = (⋃ g : {g : G // g ≠ 1}, (fixedSpace k G g.val : Set (G → k)))ᶜ := by
  ext v
  rw [Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · rintro hv ⟨g, h⟩
    exact g.property (hv g.val ((mem_fixed k G g.val v).mp h))
  · intro hv g hg
    by_contra hne
    exact hv ⟨⟨g, hne⟩, (mem_fixed k G g v).mpr hg⟩

theorem finite_union_compl_nonempty [Finite G] :
    (⋃ g : {g : G // g ≠ 1}, (fixedSpace k G g.val : Set (G → k)))ᶜ.Nonempty := by
  rw [← free_eq_compl]
  exact ⟨unitVector k G, fun g => (unit_stabilizer k G g).mp⟩

theorem frame_free (g : ℕ) :
    (freeLocus ℚ (Matrix.GeneralLinearGroup (Fin (2 * g)) (ZMod 3))).Nonempty := by
  exact ⟨unitVector ℚ _, fun h => (unit_stabilizer ℚ _ h).mp⟩

end Q473Plus.Regular80F7
