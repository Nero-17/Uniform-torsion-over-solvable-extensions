import TowerPeriod25Special

namespace Q473Plus.Cad

variable {G Γ I : Type} [Group G] [Group Γ] [MulAction G I]
    (o : I) (r : I → G) (hr : ∀ i, r i • o = i)

def blockReturn (g : G) (i : I) : MulAction.stabilizer G o :=
  ⟨(r (g • i))⁻¹ * g * r i, by
    change ((r (g • i))⁻¹ * g * r i) • o = o
    rw [mul_smul, hr, mul_smul, inv_smul_eq_iff, hr]⟩

variable (π : MulAction.stabilizer G o →* Γ)

def inducedBlock (g : G) (i : I) : Γ :=
  π (blockReturn o r hr g i)

theorem inducedBlock_mul (g h : G) (i : I) :
    inducedBlock o r hr π (g * h) i =
      inducedBlock o r hr π g (h • i) * inducedBlock o r hr π h i := by
  unfold inducedBlock
  rw [← map_mul]
  apply congrArg π
  apply Subtype.ext
  change (r ((g * h) • i))⁻¹ * (g * h) * r i =
    ((r (g • h • i))⁻¹ * g * r (h • i)) * ((r (h • i))⁻¹ * h * r i)
  rw [mul_smul]
  group

theorem inducedBlock_origin (h0 : r o = 1) (a : MulAction.stabilizer G o) :
    inducedBlock o r hr π (a : G) o = π a := by
  unfold inducedBlock
  apply congrArg π
  apply Subtype.ext
  change (r ((a : G) • o))⁻¹ * (a : G) * r o = (a : G)
  have e : (a : G) • o = o := a.property
  rw [e, h0, inv_one, one_mul, mul_one]

theorem inducedBlock_residue (h0 : r o = 1) :
    residueStalkImage (inducedBlock o r hr π) (MonoidHom.id G) o =
      (π.range : Set Γ) := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, (inducedBlock_origin o r hr π h0 ⟨a, ha⟩).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.property, inducedBlock_origin o r hr π h0 a⟩

end Q473Plus.Cad
