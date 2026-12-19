import Mathlib

namespace Q473.Division

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]

/-- Linear data for realizing a rational factor after clearing denominators.
The case of the identity projector is allowed. -/
structure ClearedIdempotentImage (ρ : G →* Module.End ℚ V) (L : Submodule ℤ V)
    (H : Subgroup G) (e f : Module.End ℚ V) : Prop where
  same_range : LinearMap.range f = LinearMap.range e
  nonzero : LinearMap.range f ≠ ⊥
  proper : e ≠ 1 → LinearMap.range f ≠ ⊤
  stable : ∀ g ∈ H, ∀ x ∈ LinearMap.range f, ρ g x ∈ LinearMap.range f
  integral : Set.MapsTo f L L
  equivariant : ∀ g ∈ H, Commute (ρ g) f
  span_image : Submodule.span ℚ (f '' (L : Set V)) = LinearMap.range f
  integral_nonzero : ∃ x ∈ L, f x ≠ 0
  integral_stable : ∀ g ∈ H, Set.MapsTo (ρ g) (f '' (L : Set V)) (f '' (L : Set V))

/-- Clearing a nonzero rational projector preserves its image. The integral image
spans that space and is stable under the same subgroup. -/
theorem cleared_idempotent_image (ρ : G →* Module.End ℚ V) (L : Submodule ℤ V)
    (H : Subgroup G) (e : Module.End ℚ V) (m : ℤ)
    (hspan : Submodule.span ℚ (L : Set V) = ⊤)
    (hL : ∀ g ∈ H, Set.MapsTo (ρ g) L L)
    (he : e * e = e) (hne : e ≠ 0) (hm : m ≠ 0)
    (hcomm : ∀ g ∈ H, Commute (ρ g) e)
    (hclear : Set.MapsTo ((m : ℚ) • e) L L) :
    ClearedIdempotentImage ρ L H e ((m : ℚ) • e) := by
  have hrange := LinearMap.range_smul e (m : ℚ) (by exact_mod_cast hm)
  have hn : LinearMap.range ((m : ℚ) • e) ≠ ⊥ :=
    fun h => hne (LinearMap.range_eq_bot.mp (hrange.symm.trans h))
  have hcommute : ∀ g ∈ H, Commute (ρ g) ((m : ℚ) • e) := by
    intro g hg
    change ρ g * ((m : ℚ) • e) = ((m : ℚ) • e) * ρ g
    rw [mul_smul_comm, smul_mul_assoc, (hcomm g hg).eq]
  have himage : Submodule.span ℚ (((m : ℚ) • e) '' (L : Set V)) =
      LinearMap.range ((m : ℚ) • e) := by
    rw [← Submodule.map_span, hspan, Submodule.map_top]
  refine ⟨hrange, hn, ?_, ?_, hclear, hcommute, himage, ?_, ?_⟩
  · intro hproper htop
    apply hproper
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.mp (hrange.symm.trans htop) x
    exact congrArg (fun f : Module.End ℚ V => f y) he
  · intro g hg x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨ρ g y, congrArg (fun f : Module.End ℚ V => f y) (hcommute g hg).eq.symm⟩
  · by_contra h
    apply hn
    rw [← himage]
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change ((m : ℚ) • e) x = 0
    exact Classical.byContradiction fun hne' => h ⟨x, hx, hne'⟩
  · intro g hg
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, hL g hg hx,
      congrArg (fun f : Module.End ℚ V => f x) (hcommute g hg).eq.symm⟩

/-- Transfer a geometric factor property along the equality of rational images.
The degree is the original degree multiplied by the subgroup index. -/
theorem exists_bounded_cm_image {ρ : G →* Module.End ℚ V} {L : Submodule ℤ V}
    {H : Subgroup G} [H.FiniteIndex] {e f : Module.End ℚ V}
    (him : ClearedIdempotentImage ρ L H e f)
    (CM : Submodule ℚ V → Prop) (hCM : CM (LinearMap.range e))
    {degree d bound : ℕ} (hd : degree ≤ d) (hindex : H.index ≤ bound) :
    degree * H.index ≤ d * bound ∧
      ∃ W : Submodule ℚ V, W = LinearMap.range f ∧ CM W ∧ W ≠ ⊥ ∧
        (e ≠ 1 → W ≠ ⊤) ∧ ∀ g ∈ H, ∀ x ∈ W, ρ g x ∈ W := by
  exact ⟨Nat.mul_le_mul hd hindex, LinearMap.range f, rfl, him.same_range.symm ▸ hCM,
    him.nonzero, him.proper, him.stable⟩

end Q473.Division
