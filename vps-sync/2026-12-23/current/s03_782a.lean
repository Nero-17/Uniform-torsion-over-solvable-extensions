import Mathlib

namespace Q473.CE74.Odd782
open scoped commutatorElement
variable {K G : Type*} [Field K] [Group G]
abbrev V (k : Type*) := k × k × k × k

def shear (x : V K) : V K :=
  (x.1 + x.2.1, x.2.1, x.2.2.1, x.2.2.2 - x.2.2.1)

def upper (b : K) (x : V K) : V K :=
  (x.1 + b * x.2.2.2, x.2.1 + b * x.2.2.1, x.2.2.1, x.2.2.2)

def root (a : K) (x : V K) : V K :=
  (x.1 + a * x.2.2.1, x.2.1, x.2.2.1, x.2.2.2)

/-- Scale the symmetric off-diagonal block by a/2 to obtain every
parameter directly. The generating set uses all changes of symplectic frame. -/
theorem perfect (odd : (2 : K) ≠ 0)
    (ρ : G →* Equiv.Perm (V K)) (faithful : Function.Injective ρ)
    (d : G) (u t : K → G)
    (hd : ∀ x, ρ d x = shear x)
    (hu : ∀ b x, ρ (u b) x = upper b x)
    (ht : ∀ a x, ρ (t a) x = root a x)
    (gen : Subgroup.closure {y : G | ∃ (g : G) (a : K), g * t a * g⁻¹ = y} = ⊤) :
    (∀ (g : G) (a : K), g * t a * g⁻¹ ∈ commutator G) ∧
    commutator G = ⊤ := by
  have basic (a : K) : t a ∈ commutator G := by
    have rel : d * u (a / 2) = t a * u (a / 2) * d := by
      apply faithful
      apply Equiv.ext
      intro x
      apply Prod.ext
      · simp only [map_mul, Equiv.Perm.mul_apply, hd, hu, ht, shear, upper, root]
        field_simp
        <;> ring
      apply Prod.ext
      all_goals
        simp only [map_mul, Equiv.Perm.mul_apply, hd, hu, ht, shear, upper, root]
        <;> field_simp
        <;> ring
    have eq : ⁅d, u (a / 2)⁆ = t a := by
      change d * u (a / 2) * d⁻¹ * (u (a / 2))⁻¹ = t a
      rw [rel]
      group
    rw [← eq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top d)
      (Subgroup.mem_top (u (a / 2)))
  have alltrans (g : G) (a : K) : g * t a * g⁻¹ ∈ commutator G :=
    (inferInstance : (commutator G).Normal).conj_mem _ (basic a) g
  refine ⟨alltrans, top_unique ?_⟩
  rw [← gen]
  apply (Subgroup.closure_le _).2
  rintro y ⟨g, a, rfl⟩
  exact alltrans g a

end Q473.CE74.Odd782
