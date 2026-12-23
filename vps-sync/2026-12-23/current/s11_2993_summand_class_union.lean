import Mathlib

namespace Q473.Summand2993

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

/-- The subgroup isomorphism is the one induced by the given large change of basis. -/
structure Change (H D : Subgroup (Big p g)) where
  e : Big p g
  c : H ≃* D
  eq : ∀ (h : H) x, e (h.val x) = (c h).val (e x)

noncomputable def move (u : Change H D) (s : Frame p g H) : Frame p g D where
  j := u.e.toLinearMap.comp s.j
  q := s.q.comp u.e.symm.toLinearMap
  act := s.act.comp u.c.symm.toMonoidHom
  split x := by
    change s.q (u.e.symm (u.e (s.j x))) = x
    rw [u.e.symm_apply_apply, s.split]
  inj_eq h x := by
    change u.e (s.j (s.act (u.c.symm h) x)) = h.val (u.e (s.j x))
    rw [s.inj_eq, u.eq, u.c.apply_symm_apply]
  proj_eq h x := by
    change s.q (u.e.symm (h.val x)) = s.act (u.c.symm h) (s.q (u.e.symm x))
    rw [← s.proj_eq]
    apply congrArg s.q
    apply u.e.injective
    rw [u.e.apply_symm_apply, u.eq, u.c.apply_symm_apply, u.e.apply_symm_apply]

theorem move_range (u : Change H D) (s : Frame p g H) :
    (move u s).act.range = s.act.range := by
  apply SetLike.ext
  intro x
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨u.c.symm h, rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨u.c h, ?_⟩
    change s.act (u.c.symm (u.c h)) = _
    rw [u.c.symm_apply_apply]

def Equivalent (s t : Frame p g H) : Prop :=
  ∃ e : Small p g, ∀ h x, e (s.act h x) = t.act h (e x)

def Conjugate (A B : Subgroup (Small p g)) : Prop :=
  ∃ e : Small p g, ∀ x : Small p g, x ∈ A ↔ e * x * e⁻¹ ∈ B

theorem class_union {ι : Type*} [Fintype ι]
    (large : ι → Subgroup (Big p g)) (admissible : Subgroup (Big p g) → Prop)
    (cover : ∀ H, admissible H → ∃ i, Nonempty (Change H (large i)))
    (types : ∀ i, ∃ T : Finset (Frame p g (large i)),
      ∀ s : Frame p g (large i), ∃ t ∈ T, Equivalent s t)
    (basis_change : ∀ i (s t : Frame p g (large i)), Equivalent s t →
      Conjugate s.act.range t.act.range) :
    ∃ table : Finset (Subgroup (Small p g)), ∀ H, admissible H →
      ∀ s : Frame p g H, ∃ A ∈ table, Conjugate s.act.range A := by
  classical
  choose T ht using types
  let row (i : ι) := (T i).image (fun t => t.act.range)
  refine ⟨Finset.univ.biUnion row, ?_⟩
  intro H hH s
  obtain ⟨i, ⟨u⟩⟩ := cover H hH
  obtain ⟨t, hmem, he⟩ := ht i (move u s)
  refine ⟨t.act.range, Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨t, hmem, rfl⟩⟩, ?_⟩
  rw [← move_range u s]
  exact basis_change i (move u s) t he

end Q473.Summand2993
