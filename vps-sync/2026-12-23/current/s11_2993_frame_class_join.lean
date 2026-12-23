import Mathlib

namespace Q473.FrameRange2993

-- Verbatim correspondence with Q473.Summand2993 in 1075:2
-- s11_2993_summand_class_union.lean SHA256 5b43b578107aac097b1d15952b59fbf34a8d14791450e100a11413c4b82dee00
-- L 6, LatticeAut 7, Big 8, Small 9, Frame 12–18, Equivalent 57–58, Conjugate 60–61.
variable (p : ℕ) [Fact p.Prime] (g : ℕ)
abbrev L (n : ℕ) := Fin n → ℤ_[p]
abbrev LatticeAut (n : ℕ) := L p n ≃ₗ[ℤ_[p]] L p n
abbrev Big := LatticeAut p (16 * g)
abbrev Small := LatticeAut p (2 * g)

/-- A choice of coordinates on a split summand, including the equivariant retraction. -/
structure Frame (H : Subgroup (Big p g)) where
  j : L p (2*g) →ₗ[ℤ_[p]] L p (16*g)
  q : L p (16*g) →ₗ[ℤ_[p]] L p (2*g)
  act : H →* Small p g
  split : ∀ x, q (j x) = x
  inj_eq : ∀ (h : H) x, j (act h x) = h.val (j x)
  proj_eq : ∀ (h : H) x, q (h.val x) = act h (q x)

variable {p g} {H D : Subgroup (Big p g)}
def Equivalent (s t : Frame p g H) : Prop :=
  ∃ e : Small p g, ∀ h x, e (s.act h x) = t.act h (e x)

def Conjugate (A B : Subgroup (Small p g)) : Prop :=
  ∃ e : Small p g, ∀ x : Small p g, x ∈ A ↔ e * x * e⁻¹ ∈ B

-- Begin proof for Q473.Summand2993
theorem frame_range_conjugate (s t : Frame p g H) (hst : Equivalent s t) :
    Conjugate s.act.range t.act.range := by
  obtain ⟨e, he⟩ := hst
  have eqn (h : H) : e * s.act h * e⁻¹ = t.act h := by
    have intertwine : e * s.act h = t.act h * e := by
      apply LinearEquiv.ext
      intro y
      exact he h y
    rw [intertwine, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨e, ?_⟩
  intro x
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, (eqn h).symm⟩
  · rintro ⟨h, hx⟩
    exact ⟨h, mul_left_cancel (mul_right_cancel ((eqn h).trans hx))⟩
-- End proof

end Q473.FrameRange2993

-- The full prefix above is signed 1088:3, s11_2993_frame_range_conjugate.lean
-- SHA256 2fb7b8343b14f656de9b8ef0efd242cd8f9b9340f693a60d08b56bea89364f4f.

namespace Q473.FrameRange2993
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {H D : Subgroup (Big p g)}

structure Change (H D : Subgroup (Big p g)) where
  e : Big p g
  c : H ≃* D
  eq : ∀ (h : H) x, e (h.val x) = (c h).val (e x)

private theorem pull_action (u : Change H D) (k : D) (x : L p (16*g)) :
    u.e.symm (k.val x) = (u.c.symm k).val (u.e.symm x) := by
  apply u.e.injective
  rw [u.e.apply_symm_apply, u.eq, u.c.apply_symm_apply, u.e.apply_symm_apply]

noncomputable def move (u : Change H D) (s : Frame p g H) : Frame p g D where
  j := u.e.toLinearMap.comp s.j
  q := s.q.comp u.e.symm.toLinearMap
  act := s.act.comp u.c.symm.toMonoidHom
  split := by
    intro x
    change s.q (u.e.symm (u.e (s.j x))) = x
    rw [u.e.symm_apply_apply, s.split]
  inj_eq := by
    intro k x
    change u.e (s.j (s.act (u.c.symm k) x)) = k.val (u.e (s.j x))
    rw [s.inj_eq, u.eq, u.c.apply_symm_apply]
  proj_eq := by
    intro k x
    change s.q (u.e.symm (k.val x)) = s.act (u.c.symm k) (s.q (u.e.symm x))
    rw [pull_action, s.proj_eq]

theorem move_range (u : Change H D) (s : Frame p g H) :
    (move u s).act.range = s.act.range := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨u.c.symm k, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨u.c h, congrArg s.act (u.c.symm_apply_apply h)⟩

theorem class_union {ι : Type*} [Fintype ι]
    (large : ι → Subgroup (Big p g)) (admissible : Subgroup (Big p g) → Prop)
    (cover : ∀ H, admissible H → ∃ i, Nonempty (Change H (large i)))
    (types : ∀ i, ∃ T : Finset (Frame p g (large i)),
      ∀ s : Frame p g (large i), ∃ t ∈ T, Equivalent s t) :
    ∃ table : Finset (Subgroup (Small p g)), ∀ H, admissible H →
      ∀ s : Frame p g H, ∃ A ∈ table, Conjugate s.act.range A := by
  classical
  choose T complete using types
  let row (i : ι) := (T i).image (fun t => t.act.range)
  refine ⟨Finset.univ.biUnion row, ?_⟩
  intro H hH s
  obtain ⟨i, ⟨u⟩⟩ := cover H hH
  obtain ⟨t, ht, equiv⟩ := complete i (move u s)
  refine ⟨t.act.range, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
  · have conjugacy := frame_range_conjugate (move u s) t equiv
    rw [move_range] at conjugacy
    exact conjugacy

#print axioms class_union
end Q473.FrameRange2993
