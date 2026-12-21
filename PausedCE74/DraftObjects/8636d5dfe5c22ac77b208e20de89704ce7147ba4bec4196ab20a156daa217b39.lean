import Q473VolumeActualGenericLength
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

noncomputable def volumeDiscCenterPacking
    {C D : Type} {P : C → Type} (e deg : C → ℕ)
    (center : D → Σ c, P c)
    (label : ∀ c, Fin (deg c) ≃ P c)
    (disc : ∀ c (p : P c), Fin (e c) ≃ {x : D // center x = ⟨c, p⟩}) :
    (Σ c, Fin (e c) × Fin (deg c)) ≃ D := by
  let pack : (Σ c, Fin (e c) × Fin (deg c)) ≃
      (Σ t : Σ c, P c, Fin (e t.1)) :=
    { toFun := fun x => ⟨⟨x.1, label x.1 x.2.2⟩, x.2.1⟩
      invFun := fun x => ⟨x.1.1, x.2, (label x.1.1).symm x.1.2⟩
      left_inv := by
        rintro ⟨c, i, j⟩
        simp
      right_inv := by
        rintro ⟨⟨c, p⟩, i⟩
        simp }
  exact pack.trans ((Equiv.sigmaCongrRight
    (fun t : Σ c, P c => disc t.1 t.2)).trans (Equiv.sigmaFiberEquiv center))

open Fin.CommRing in
theorem volume_disc_center_mass {J G : Type} [Group G]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → G) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)] [∀ n i, DecidableEq (C n i)]
    (labels : ∀ n i, Finset (C n i))
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (labelEq : ∀ n i, labels n i = discMarked (ρ i) (eps i) (e n i))
    {P : ∀ n i, C n i → Type} [∀ n i c, Fintype (P n i c)]
    (center : ∀ n i, D n → Σ c, P n i c)
    (disc : ∀ n i c (p : P n i c), Fin (e n i c) ≃ {s // center n i s = ⟨c,p⟩})
    (count : ∀ n i c, Fintype.card (P n i c) = deg n i c)
    (turn : ∀ n i c p j, σ n i (disc n i c p j).val = (disc n i c p (j+1)).val)
    (marked : ∀ n, J → D n → Prop) [∀ n i, DecidablePred (marked n i)]
    (same : ∀ n i s, marked n i s ↔ (center n i s).1 ∈ labels n i) :
    ∀ i, Tendsto (fun n => ((Finset.univ.filter (marked n i)).card : ℝ) /
      Fintype.card (D n)) atTop (𝓝 0) := by
  let label := fun n i c => (Fintype.equivFinOfCardEq (count n i c)).symm
  let E := fun n i => volumeDiscCenterPacking (e n i) (deg n i) (center n i)
    (label n i) (disc n i)
  have step : ∀ n i c j k, σ n i (E n i ⟨c,j,k⟩) = E n i ⟨c,j+1,k⟩ :=
    fun n i c j k => turn n i c (label n i c k) j
  obtain ⟨_, mass, _⟩ := volume_actual_generic_length ρ eps pos σ null e deg E step
  intro i
  apply (mass i).congr'
  refine Eventually.of_forall fun n => ?_
  have hset : (Finset.univ.filter (fun d : D n =>
      ((E n i).symm d).1 ∈ discMarked (ρ i) (eps i) (e n i))) =
      Finset.univ.filter (marked n i) := by
    ext s
    obtain ⟨⟨c,j,k⟩, rfl⟩ := (E n i).surjective s
    have hc : center n i (E n i ⟨c,j,k⟩) = ⟨c,label n i c k⟩ :=
      (disc n i c (label n i c k) j).property
    simp only [Finset.mem_filter, same, hc, labelEq, Equiv.symm_apply_apply]
  exact congrArg (fun s : Finset (D n) => (s.card : ℝ) / Fintype.card (D n)) hset
#print axioms volume_disc_center_mass
end Q473Plus.Cad
