import TowerPeriod25Special
import TowerPeriod25Cocycle

namespace Q473Plus.Cad

variable {G Γ I K L : Type} [Group G] [Group Γ] [MulAction G I]
  [Group K] [Group L] [MulAction K I] [MulAction L I]

/-- A configuration map identifies the blocks and their linear actions. -/
theorem residueStalk_of_induced (o : I) (r : I → K)
    (hr : ∀ i, r i • o = i) (h0 : r o = 1)
    (π : MulAction.stabilizer K o →* Γ) (ρ : K →* G)
    (c : G → I → Γ) (act : ∀ (a : K) (i : I), ρ a • i = a • i)
    (blocks : ∀ a i, c (ρ a) i = inducedBlock o r hr π a i) :
    residueStalkImage c ρ o = (π.range : Set Γ) := by
  rw [← inducedBlock_residue o r hr π h0]
  ext z
  change (∃ a : K, ρ a • o = o ∧ c (ρ a) o = z) ↔
    ∃ a : K, a • o = o ∧ inducedBlock o r hr π a o = z
  simp only [act, blocks]

theorem induced_configuration_conjugacy
    (o : I) (r : I → G) (hr : ∀ i, r i • o = i)
    (π : MulAction.stabilizer G o →* Γ)
    (i j : I) (s : I → K) (t : I → L)
    (hs : ∀ u, s u • i = u) (ht : ∀ u, t u • j = u)
    (si : s i = 1) (tj : t j = 1)
    (σ : MulAction.stabilizer K i →* Γ)
    (δ : MulAction.stabilizer L j →* Γ)
    (ρ : K →* G) (τ : L →* G)
    (leftAct : ∀ (a : K) (u : I), ρ a • u = a • u)
    (rightAct : ∀ (b : L) (u : I), τ b • u = b • u)
    (leftBlock : ∀ a u, inducedBlock o r hr π (ρ a) u = inducedBlock i s hs σ a u)
    (rightBlock : ∀ b u, inducedBlock o r hr π (τ b) u = inducedBlock j t ht δ b u)
    (g : G) (conj : ∀ x, x ∈ τ.range ↔ ∃ y ∈ ρ.range, x = g * y * g⁻¹) :
    ∃ γ : Γ, (δ.range : Set Γ) =
      (fun z => γ * z * γ⁻¹) '' (σ.range : Set Γ) := by
  have trans : ∀ u v : I, ∃ b : L, τ b • u = v := by
    intro u v
    refine ⟨t v * (t u)⁻¹, ?_⟩
    have e : (t u)⁻¹ • u = j := by rw [inv_smul_eq_iff, ht]
    rw [rightAct, mul_smul, e, ht]
  rw [← residueStalk_of_induced j t ht tj δ τ (inducedBlock o r hr π) rightAct rightBlock,
      ← residueStalk_of_induced i s hs si σ ρ (inducedBlock o r hr π) leftAct leftBlock]
  exact residueStalk_conjugacy _ (inducedBlock_mul o r hr π) ρ τ i j g conj trans

end Q473Plus.Cad
