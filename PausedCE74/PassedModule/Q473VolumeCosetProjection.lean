import Q473VolumeCosetFixedIntersection

namespace Q473Plus.Cad
variable {G : Type*} [Group G]

def volumeCosetProjection {H K : Subgroup G} (h : H ≤ K) : G ⧸ H → G ⧸ K :=
  Quotient.lift (fun x : G => (x : G ⧸ K)) (by
    intro a b hab
    exact QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp
      (show (a : G ⧸ H) = (b : G ⧸ H) from Quotient.sound hab))))

theorem volume_coset_projection_surjective {H K : Subgroup G} (h : H ≤ K) :
    Function.Surjective (volumeCosetProjection h) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro x
  exact ⟨(x : G ⧸ H), rfl⟩

theorem volume_coset_projection_equivariant {H K : Subgroup G} (h : H ≤ K)
    (γ : G) (y : G ⧸ H) :
    volumeCosetProjection h (γ • y) = γ • volumeCosetProjection h y := by
  refine Quotient.inductionOn y ?_
  intro x
  rfl

theorem volume_coset_projection_fixed (H : ℕ → Subgroup G) (down : Antitone H) (γ : G) :
    let F := fun n => volumeCosetProjection (iInf_le H n) ⁻¹'
      {y : G ⧸ H n | γ • y = y}
    Antitone F ∧ (⋂ n, F n) = {y : G ⧸ (⨅ n, H n) | γ • y = y} := by
  intro F
  obtain ⟨mono, inter⟩ := volume_coset_fixed_intersection H down γ
  constructor
  · intro i j hij y
    refine Quotient.inductionOn y ?_
    intro x
    intro hx
    change ((γ * x : G) : G ⧸ H j) = (x : G ⧸ H j) at hx
    change ((γ * x : G) : G ⧸ H i) = (x : G ⧸ H i)
    exact QuotientGroup.eq.mpr (down hij (QuotientGroup.eq.mp hx))
  · ext y
    refine Quotient.inductionOn y ?_
    intro x
    rw [Set.mem_iInter]
    have hx := Set.ext_iff.mp inter x
    rw [Set.mem_iInter] at hx
    exact hx

end Q473Plus.Cad
