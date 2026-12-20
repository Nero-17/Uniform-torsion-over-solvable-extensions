import Mathlib

namespace Q473Late.BracketDepth

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

inductive Word (B : M →ₗ[R] M →ₗ[R] M) (L : Submodule R M) : ℕ → M → Prop
  | leaf {x} : x ∈ L → Word B L 1 x
  | node {i j x y} : Word B L i x → Word B L j y → Word B L (i+j) (B x y)

theorem depth (B : M →ₗ[R] M →ₗ[R] M) (L D : Submodule R M) (p : R)
    (gen : ∀ x ∈ L, ∀ y ∈ L, B x y ∈ D)
    (small : ∀ z ∈ D, ∃ w ∈ L, z = p^12 • w)
    {j : ℕ} {z : M} (h : Word B L j z) :
    0 < j ∧ (∃ w ∈ L, z = p^(12*(j-1)) • w) ∧
      (2 ≤ j → ∃ w ∈ D, z = p^(12*(j-2)) • w) := by
  induction h with
  | @leaf x hx => exact ⟨by decide, ⟨x, hx, by simp⟩, by omega⟩
  | @node i j x y _ _ ih jh =>
    obtain ⟨hi, ⟨u, hu, rfl⟩, _⟩ := ih
    obtain ⟨hj, ⟨v, hv, rfl⟩, _⟩ := jh
    have hd := gen u hu v hv
    obtain ⟨w, hw, he⟩ := small _ hd
    have scale (a b : R) : B (a • u) (b • v) = (a * b) • B u v := by
      rw [B.map_smul a u]
      change a • B u (b • v) = _
      rw [(B u).map_smul b v, smul_smul]
    rw [scale, ← pow_add, show 12*(i-1)+12*(j-1) = 12*(i+j-2) by omega]
    refine ⟨by omega, ⟨w, hw, ?_⟩, fun _ => ⟨_, hd, rfl⟩⟩
    rw [he, smul_smul, ← pow_add, show 12*(i+j-2)+12 = 12*(i+j-1) by omega]

end Q473Late.BracketDepth
