import Q473VolumeGroupEnvelope

namespace Q473Plus.Cad

theorem volume_stage_hu_inter {Δ : Type} [Group Δ] (tower : ℕ → Subgroup Δ)
    (H : Subgroup Δ) (b : ℕ) (inter : (⨅ n, tower n) = H) :
    (⨅ n, (tower n).comap (tower b).subtype) = H.comap (tower b).subtype := by
  ext x
  rw [← inter]
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]

theorem volume_stage_hu {Δ : Type} [Group Δ] (tower : ℕ → Subgroup Δ)
    (H : Subgroup Δ) (b : ℕ) (inter : (⨅ n, tower n) = H) (g : tower b) :
    {x : tower b | x⁻¹ * (g * x) ∈ (⨅ n, (tower n).comap (tower b).subtype)} =
    {x : tower b | ((x⁻¹ * (g * x) : tower b) : Δ) ∈ H} := by
  rw [volume_stage_hu_inter tower H b inter]
  rfl

#print axioms volume_stage_hu
end Q473Plus.Cad
