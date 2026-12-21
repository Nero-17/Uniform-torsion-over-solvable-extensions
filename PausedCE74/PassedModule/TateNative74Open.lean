import TateNative74Continuous
namespace Q473Plus.Cad.Fiber7
open Filter Topology
variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]

theorem cosetContinuous74 (V : Subgroup U) (hV : IsOpen (V : Set U))
    {n : ℕ} (e : (U ⧸ V) ≃ Fin n)
    (ρ : U →* Equiv.Perm (Fin n))
    (hρ : ∀ g i, ρ g i = e (g • e.symm i))
    [TopologicalSpace (Equiv.Perm (Fin n))] : Continuous ρ := by
  have fiber (x y : U) :
      IsOpen {g : U | (QuotientGroup.mk (g * x) : U ⧸ V) = QuotientGroup.mk y} := by
    have hopen : IsOpen ((fun g : U => y⁻¹ * (g * x)) ⁻¹' (V : Set U)) :=
      hV.preimage (continuous_const.mul (continuous_id.mul continuous_const))
    convert hopen using 1
    ext g
    change ((QuotientGroup.mk (g * x) : U ⧸ V) = QuotientGroup.mk y) ↔ y⁻¹ * (g * x) ∈ V
    rw [eq_comm, QuotientGroup.eq]
  have coord (i j : Fin n) : IsOpen {g : U | ρ g i = j} := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (e.symm i)
    obtain ⟨y, hy⟩ := Quotient.exists_rep (e.symm j)
    convert fiber x y using 1
    ext g
    change ρ g i = j ↔ (QuotientGroup.mk (g * x) : U ⧸ V) = QuotientGroup.mk y
    change (QuotientGroup.mk x : U ⧸ V) = e.symm i at hx
    change (QuotientGroup.mk y : U ⧸ V) = e.symm j at hy
    rw [hρ, ← hx, hy, Equiv.apply_eq_iff_eq_symm_apply]
    rfl
  rw [continuous_iff_continuousAt]
  intro g
  have hall : ∀ᶠ u in 𝓝 g, ∀ i : Fin n, ρ u i = ρ g i :=
    Filter.eventually_all.mpr (fun i => (coord i (ρ g i)).mem_nhds
      (show g ∈ {u : U | ρ u i = ρ g i} from rfl))
  have he : ρ =ᶠ[𝓝 g] (fun _ : U => ρ g) := hall.mono (fun _ h => Equiv.ext h)
  exact tendsto_const_nhds.congr' he.symm

theorem openIndex74 (t : Finset U) (ht : Dense (Subgroup.closure (↑t : Set U) : Set U))
    (n : ℕ) : {V : Subgroup U | IsOpen (V : Set U) ∧ V.FiniteIndex ∧ V.index = n}.Finite := by
  classical
  letI : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  apply (continuousStabilizers74 (B := Equiv.Perm (Fin n)) (X := Fin n) t ht).subset
  intro V hV
  obtain ⟨ho, hf, rfl⟩ := hV
  letI : V.FiniteIndex := hf
  letI := Fintype.ofFinite (U ⧸ V)
  let e : (U ⧸ V) ≃ Fin V.index := Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card]; rfl)
  let ρ : U →* Equiv.Perm (Fin V.index) :=
    { toFun := fun g => e.symm.trans ((MulAction.toPerm g).trans e)
      map_one' := by
        apply Equiv.ext
        intro i
        change e ((1 : U) • e.symm i) = i
        rw [one_smul, Equiv.apply_symm_apply]
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro i
        change e ((g*h) • e.symm i) = e (g • e.symm (e (h • e.symm i)))
        rw [Equiv.symm_apply_apply, mul_smul] }
  refine ⟨ρ, cosetContinuous74 V ho e ρ (fun _ _ => rfl), e (QuotientGroup.mk (1 : U)), ?_⟩
  apply SetLike.ext
  intro g
  change e (g • e.symm (e (QuotientGroup.mk (1 : U)))) =
    e (QuotientGroup.mk (1 : U)) ↔ g ∈ V
  rw [e.symm_apply_apply, e.injective.eq_iff]
  change (QuotientGroup.mk (g * 1) : U ⧸ V) = QuotientGroup.mk (1 : U) ↔ g ∈ V
  rw [mul_one, QuotientGroup.eq]
  simp

theorem openSmall74 (t : Finset U) (ht : Dense (Subgroup.closure (↑t : Set U) : Set U))
    (d : ℕ) : {V : Subgroup U | IsOpen (V : Set U) ∧ V.FiniteIndex ∧ V.index ≤ d}.Finite := by
  apply ((Set.finite_Iic d).biUnion (fun n _ => openIndex74 t ht n)).subset
  intro V h
  exact Set.mem_iUnion.mpr ⟨V.index, Set.mem_iUnion.mpr ⟨h.2.2, h.1, h.2.1, rfl⟩⟩

end Q473Plus.Cad.Fiber7
