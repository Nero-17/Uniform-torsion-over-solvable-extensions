import Q473Plus.Effect.BettiDivision
import Q473Plus.Effect.LatticeBetti
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.Variety Q473.DepthBridge
variable {V U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℝ U]
    (Λ : AddSubgroup V) (i : V →+ U) (inj : Function.Injective i) (N : ℕ) (hn : 0 < N)
    {K R : Type} [Field K] [Ring R] [Module R V] {A : AbelianVariety K}
    {L : Subring R} (e : ↥(groundOrder A) ≃+* ↥L) (a : R →+* Module.End ℝ U)
    (comm : ∀ (r : R) v, i (r • v) = a r (i v))
    (pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ)

include comm pres in
theorem preserve_real_lattice (z : L) (y : U) (hy : y ∈ Λ.map i) :
    a z.val y ∈ Λ.map i := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨z.val • x,pres z x hx,comm _ _⟩

theorem compare_lattice
    (t : ↥(division (U ⧸ Λ.map i) N) ≃+ ↥(division A.Points N))
    (nat : ∀ (z : L) x, (t.symm (groundLevel N e z x)).val =
      QuotientAddGroup.map (Λ.map i) (Λ.map i) (a z.val).toAddMonoidHom
        (preserve_real_lattice Λ i a comm pres z) (t.symm x).val)
    (z : L) (x : ↥(division A.Points N)) :
    let d := (bettiDivision Λ i inj N hn).trans t
    (d.symm (groundLevel N e z x)).val =
      QuotientAddGroup.map Λ Λ (DistribSMul.toAddMonoidHom V z.val) (pres z) (d.symm x).val :=
  lattice_natural Λ (Λ.map i) i (mapped_lattice Λ i inj) N (divisible_rational N hn)
    (torsion_free_real N hn) (image_lattice Λ i) t (DistribSMul.toAddMonoidHom V z.val)
    (pres z) (a z.val).toAddMonoidHom (preserve_real_lattice Λ i a comm pres z)
    (comm z.val) (groundLevel N e z) (nat z) x
end Q473Plus.Effect.RankTables
