import Q473.Division.ImageTower

namespace Q473.Division

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The p-power torsion of a stable subgroup, as a subtype of the ambient group. -/
abbrev rangeLayer (S : AddSubgroup A) (p n : ℕ) :=
  {x : A // x ∈ S ∧ p ^ (n + 1) • x = 0}

private def rangeLayerMap (H : Subgroup G) (S : AddSubgroup A)
    (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S) (p n : ℕ) (s : H)
    (x : rangeLayer S p n) : rangeLayer S p n :=
  ⟨(s : G) • x.val, hS s s.property x.val x.property.1, by
    rw [smul_comm (p ^ (n + 1)) (s : G), x.property.2, smul_zero]⟩

def rangeLayerAction (H : Subgroup G) (S : AddSubgroup A)
    (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S) (p n : ℕ) :
    H →* Equiv.Perm (rangeLayer S p n) where
  toFun s :=
    { toFun := rangeLayerMap H S hS p n s
      invFun := rangeLayerMap H S hS p n s⁻¹
      left_inv := fun x => Subtype.ext (inv_smul_smul (s : G) x.val)
      right_inv := fun x => Subtype.ext (smul_inv_smul (s : G) x.val) }
  map_one' := Equiv.ext fun x => Subtype.ext (one_smul G x.val)
  map_mul' s t := Equiv.ext fun x => Subtype.ext (mul_smul (s : G) (t : G) x.val)

theorem rangeLayerAction_apply (H : Subgroup G) (S : AddSubgroup A)
    (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S) (p n : ℕ) (s : H) (x : rangeLayer S p n) :
    (rangeLayerAction H S hS p n s x).val = (s : G) • x.val := rfl

def rangeInclusion (S : AddSubgroup A) (p n : ℕ) : rangeLayer S p n ↪ geomLayer A p n where
  toFun x := ⟨x.val, x.property.2⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : geomLayer A p n => z.val) h)

theorem rangeInclusion_equivariant (H : Subgroup G) (S : AddSubgroup A)
    (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S) (p n : ℕ) (s : H) (x : rangeLayer S p n) :
    rangeInclusion S p n (rangeLayerAction H S hS p n s x) =
      geomLayerAction G A p n s (rangeInclusion S p n x) :=
  Subtype.ext rfl

/-- Higher torsion layers contain all lower layers, so their pointwise stabilizers decrease. -/
theorem rangeLayerAction_ker_antitone (H : Subgroup G) (S : AddSubgroup A)
    (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S) (p : ℕ) :
    Antitone (fun n => (rangeLayerAction H S hS p n).ker) := by
  intro m n hmn s hs
  have hfix : rangeLayerAction H S hS p n s = 1 := MonoidHom.mem_ker.mp hs
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  have hx : p ^ (n + 1) • x.val = 0 := by
    obtain ⟨k, hk⟩ := pow_dvd_pow p (Nat.succ_le_succ hmn)
    rw [hk, Nat.mul_comm, mul_smul, x.property.2, smul_zero]
  exact Subtype.ext (congrArg
    (fun σ : Equiv.Perm (rangeLayer S p n) => (σ ⟨x.val, x.property.1, hx⟩).val) hfix)

end Q473.Division
