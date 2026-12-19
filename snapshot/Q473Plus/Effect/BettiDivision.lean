import Q473Plus.Effect.LatticeNatural
namespace Q473Plus.Effect.RankTables
open Q473.Main
variable {V U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℝ U]
  (L : AddSubgroup V) (i : V →+ U) (inj : Function.Injective i) (N : ℕ) (hn : 0 < N)

include inj in
theorem mapped_lattice (x : V) : i x ∈ L.map i ↔ x ∈ L := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact inj h ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

include hn in
theorem divisible_rational : Function.Surjective (fun x : V => N • x) := by
  intro x
  refine ⟨(N:ℚ)⁻¹ • x,?_⟩
  change N • ((N:ℚ)⁻¹ • x) = x
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ (by positivity)]

include hn in
theorem torsion_free_real (x : U) (h : N • x = 0) : x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

theorem image_lattice (y : U) (hy : y ∈ L.map i) : ∃ x, i x = y := by
  obtain ⟨x,_,h⟩ := hy
  exact ⟨x,h⟩

noncomputable def bettiDivision :
    ↥(division (V ⧸ L) N) ≃+ ↥(division (U ⧸ L.map i) N) :=
  latticeDivision L (L.map i) i (mapped_lattice L i inj) N
    (divisible_rational N hn) (torsion_free_real N hn) (image_lattice L i)
end Q473Plus.Effect.RankTables
