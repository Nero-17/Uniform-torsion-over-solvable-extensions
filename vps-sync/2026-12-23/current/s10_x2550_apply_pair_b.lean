import Mathlib

open AlgebraicGeometry Topology TopologicalSpace Set
namespace Q473Plus.Volume.Branches2550
universe u
variable (X : Scheme.{u}) [JacobsonSpace X]
variable (h : ∀ x : X, IsClosed ({x} : Set X) →
  (minimalPrimes (X.presheaf.stalk x)).Subsingleton)

include h in
theorem components_equal {A B : Set X} (ha : A ∈ irreducibleComponents X)
    (hb : B ∈ irreducibleComponents X) (hit : (A ∩ B).Nonempty) : A = B := by
  have ca := isClosed_of_mem_irreducibleComponents A ha
  have cb := isClosed_of_mem_irreducibleComponents B hb
  obtain ⟨x, ⟨xa, xb⟩, hx⟩ := nonempty_inter_closedPoints hit (ca.inter cb).isLocallyClosed
  obtain ⟨a, ga⟩ := QuasiSober.sober ha.1 ca
  obtain ⟨b, gb⟩ := QuasiSober.sober hb.1 cb
  have ra : a ∈ range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact ga.specializes xa
  have rb : b ∈ range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact gb.specializes xb
  obtain ⟨p, rfl⟩ := ra
  obtain ⟨q, rfl⟩ := rb
  letI : p.asIdeal.IsPrime := p.2
  letI : q.asIdeal.IsPrime := q.2
  obtain ⟨m, hm, mp⟩ := Ideal.exists_minimalPrimes_le (show ⊥ ≤ p.asIdeal from bot_le)
  obtain ⟨n, hn, nq⟩ := Ideal.exists_minimalPrimes_le (show ⊥ ≤ q.asIdeal from bot_le)
  have eq := h x hx hm hn
  subst n
  let z : PrimeSpectrum (X.presheaf.stalk x) := ⟨m, hm.1.1⟩
  have sp := ((PrimeSpectrum.le_iff_specializes z p).mp mp).map (X.fromSpecStalk x).continuous
  have sq := ((PrimeSpectrum.le_iff_specializes z q).mp nq).map (X.fromSpecStalk x).continuous
  have az : A ⊆ closure {X.fromSpecStalk x z} :=
    (ga.mem_closed_set_iff isClosed_closure).mp (specializes_iff_mem_closure.mp sp)
  have bz : B ⊆ closure {X.fromSpecStalk x z} :=
    (gb.mem_closed_set_iff isClosed_closure).mp (specializes_iff_mem_closure.mp sq)
  exact subset_antisymm (az.trans (hb.2 isGenericPoint_closure.isIrreducible bz))
    (bz.trans (ha.2 isGenericPoint_closure.isIrreducible az))

include h in
theorem open_neighbourhood [NoetherianSpace X] (x : X) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ IsIrreducible U := by
  let A := irreducibleComponent x
  have ha : A ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  refine ⟨A, mem_irreducibleComponent, ?_, ha.1⟩
  have hf : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  have hc : IsClosed (⋃ B ∈ irreducibleComponents X \ {A}, B) :=
    hf.sdiff.isClosed_biUnion fun B hb => isClosed_of_mem_irreducibleComponents B hb.1
  have eq : Aᶜ = ⋃ B ∈ irreducibleComponents X \ {A}, B := by
    ext y
    constructor
    · intro hy
      refine mem_iUnion₂.mpr ⟨irreducibleComponent y,
        ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩, mem_irreducibleComponent⟩
      intro he
      exact hy ((Set.mem_singleton_iff.mp he) ▸ (mem_irreducibleComponent (x := y)))
    · intro hy haY
      obtain ⟨B, hb, hyB⟩ := mem_iUnion₂.mp hy
      exact hb.2 (Set.mem_singleton_iff.mpr (components_equal X h hb.1 ha ⟨y, hyB, haY⟩))
  exact isClosed_compl_iff.mp (eq.symm ▸ hc)

end Q473Plus.Volume.Branches2550
