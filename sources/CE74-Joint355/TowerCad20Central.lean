import Mathlib
namespace Q473Plus.Cad

theorem conjugation_eq_of_preconnected
    {G L : Type*} [Group G] [TopologicalSpace G] [PreconnectedSpace G]
    [Group L] [TopologicalSpace L] [T2Space L] [IsTopologicalGroup L]
    (ρ : G →* L) (hρ : Continuous ρ)
    (N : Subgroup L) [Finite N]
    (hinv : ∀ g : G, ∀ x ∈ N, ρ g * x * (ρ g)⁻¹ ∈ N)
    (g : G) (x : L) (hx : x ∈ N) :
    ρ g * x * (ρ g)⁻¹ = x := by
  let f : G → L := fun t => ρ t * x * (ρ t)⁻¹
  have hf : Continuous f := (hρ.mul continuous_const).mul hρ.inv
  have hfin : (↑N : Set L).Finite := Set.toFinite _
  have hopen : IsOpen (f ⁻¹' {x}) := by
    have heq : f ⁻¹' {x} = (f ⁻¹' ((↑N : Set L) \ {x}))ᶜ := by
      ext t
      have ht : f t ∈ N := hinv t x hx
      simp [ht]
    rw [heq]
    have hdiff : ((↑N : Set L) \ {x}).Finite := hfin.sdiff
    exact (hdiff.isClosed.preimage hf).isOpen_compl
  have hc : IsClopen (f ⁻¹' {x}) :=
    ⟨isClosed_singleton.preimage hf, hopen⟩
  have hne : (f ⁻¹' {x}).Nonempty := ⟨1, by simp [f]⟩
  have hg : g ∈ f ⁻¹' {x} := by
    rw [hc.eq_univ hne]
    exact Set.mem_univ _
  exact hg

end Q473Plus.Cad
