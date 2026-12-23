import Mathlib

namespace Q473.Depth361
open Filter

variable {I V G : Type*}

/-- All finite coordinate valuations in one block. Zero coordinates
contribute no value. The same vector supplies all the blocks. -/
def values (val : I → V → Set ℤ) (M : Set V) (i : I) : Set ℤ :=
  {z | ∃ x ∈ M, z ∈ val i x}

def inside (val : I → V → Set ℤ) (i : I) (k : ℤ) (x : V) : Prop :=
  ∀ z ∈ val i x, k ≤ z

theorem normalize (val : I → V → Set ℤ) (M : ℕ → Set V)
    (scale : (I → ℤ) → V → V) (act : G → V → V)
    (full : ∀ h i, (values val (M h) i).Nonempty)
    (bounded : ∀ h i, BddBelow (values val (M h) i))
    (shrinks : ∀ i k, ∀ᶠ h in atTop, ∀ x ∈ M h, inside val i k x)
    (shift : ∀ d x i z, z ∈ val i (scale d x) ↔ z + d i ∈ val i x)
    (stable : ∀ h g x, x ∈ M h → act g x ∈ M h)
    (comm : ∀ g d x, act g (scale d x) = scale d (act g x)) :
    ∃ d : ℕ → I → ℤ,
      (∀ h i, IsGreatest {k | ∀ x ∈ M h, inside val i k x} (d h i)) ∧
      (∀ i, Tendsto (fun h => d h i) atTop atTop) ∧
      (∀ h, let F := scale (d h) '' M h
            (∀ y ∈ F, ∀ i, inside val i 0 y) ∧
            (∀ i, ∃ y ∈ F, 0 ∈ val i y) ∧
            (∀ g y, y ∈ F → act g y ∈ F)) := by
  let d := fun h i => sInf (values val (M h) i)
  have att : ∀ h i, ∃ x ∈ M h, d h i ∈ val i x :=
    fun h i => Int.csInf_mem (full h i) (bounded h i)
  have low : ∀ h i, ∀ x ∈ M h, inside val i (d h i) x := by
    intro h i x hx z hz
    exact csInf_le (bounded h i) (show z ∈ values val (M h) i from ⟨x,hx,hz⟩)
  have greatest : ∀ h i, IsGreatest {k | ∀ x ∈ M h, inside val i k x} (d h i) := by
    intro h i
    refine ⟨low h i, ?_⟩
    intro k hk
    obtain ⟨x,hx,hz⟩ := att h i
    exact hk x hx _ hz
  refine ⟨d, greatest, ?_, ?_⟩
  · intro i
    apply tendsto_atTop.2
    intro k
    filter_upwards [shrinks i k] with h hh
    exact (greatest h i).2 hh
  · intro h
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩ i z hz
      have hb := low h i x hx _ ((shift (d h) x i z).mp hz)
      omega
    · intro i
      obtain ⟨x,hx,hz⟩ := att h i
      refine ⟨scale (d h) x, ⟨x,hx,rfl⟩, (shift (d h) x i 0).mpr ?_⟩
      rwa [zero_add]
    · rintro g _ ⟨x,hx,rfl⟩
      exact ⟨act g x, stable h g x hx, (comm g (d h) x).symm⟩

end Q473.Depth361
