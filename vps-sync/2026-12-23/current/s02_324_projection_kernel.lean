import Q473Plus.Exact.StableProjection
import s02_324_exact_lattice

namespace Q473Plus.Exact
open Set Module Matrix
set_option maxHeartbeats 1600000

private theorem simpleImage324 {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : G →* Module.End K V)
    (Q : Module.End K V) (comm : ∀ g x, Q (ρ g x) = ρ g (Q x))
    (W : Submodule K V) (s : simpleUnder ρ ⊤ W) (nz : W.map Q ≠ ⊥) :
    simpleUnder ρ ⊤ (W.map Q) := by
  refine ⟨nz, ?_, ?_⟩
  · rintro g hg _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨ρ g x, s.2.1 g hg ⟨x, hx, rfl⟩, comm g x⟩
  intro U hu hn st
  let T := W ⊓ U.comap Q
  have nt : T ≠ ⊥ := by
    intro ht
    apply hn
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hu hy
    have h : x ∈ T := ⟨hx, hy⟩
    rw [ht, Submodule.mem_bot] at h
    rw [h, map_zero]
    exact Submodule.zero_mem _
  have ts : stableUnder ρ ⊤ T := by
    rintro g hg _ ⟨x, hx, rfl⟩
    refine ⟨s.2.1 g hg ⟨x, hx.1, rfl⟩, ?_⟩
    change Q (ρ g x) ∈ U
    rw [comm]
    exact st g hg ⟨Q x, hx.2, rfl⟩
  have wt := s.2.2 T inf_le_left nt ts
  rintro _ ⟨x, hx, rfl⟩
  exact (wt hx).2

variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

theorem projection_kernel324 {I : Type*} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (cover : (⨆ i, W i) = ⊤) (s : ∀ i, simpleUnder (transposeDual H) ⊤ (W i)) :
    ∃ P : Module.End ℚ_[p] (N → ℚ_[p]),
      (∀ g x, P (transposeDual H g x) = transposeDual H g (P x)) ∧
      (∀ g ∈ residualGroup H, ∀ x, transposeDual H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ residualGroup H, transposeDual H g x = x) → P x = x) ∧
      (∀ x, x ∈ LinearMap.range P ↔ ∀ g ∈ residualGroup H, transposeDual H g x = x) ∧
      IsCompl (LinearMap.range P) (LinearMap.ker P) ∧
      let S := fun i : {i : I // (W i).map (1 - P) ≠ ⊥} => (W i.val).map (1 - P)
      let B := differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n)
      LinearMap.ker P = (⨆ i, S i) ∧
      (∀ i, simpleUnder (transposeDual H) ⊤ (S i)) ∧
      B = Submodule.span ℤ_[p] {z | ∃ i : residualGroup H, ∃ x ∈ Lat,
        transposeDual H i.val x - x = z} ∧
      B ≤ (LinearMap.ker P).restrictScalars ℤ_[p] ∧
      IsOpen {x : LinearMap.ker P | x.val ∈ B} ∧
      IsCompact {x : LinearMap.ker P | x.val ∈ B} ∧
      (LinearMap.ker P = ⊥ → B = ⊥) := by
  obtain ⟨P, comm, fixed, retr⟩ :=
    stable_projection (transposeDual H) W cover s (residualGroup H)
  have idem (x : N → ℚ_[p]) : P (P x) = P x :=
    retr (P x) (fun g hg => fixed g hg x)
  have complP : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro _ ⟨x, rfl⟩ hx
      exact (idem x).symm.trans (LinearMap.mem_ker.mp hx)
    · apply codisjoint_iff.mpr
      apply top_unique
      intro x _
      exact Submodule.mem_sup.mpr ⟨P x, ⟨x, rfl⟩, x - P x,
        LinearMap.mem_ker.mpr (by rw [map_sub, idem, sub_self]), by abel⟩
  have kerP : LinearMap.ker P = LinearMap.range (1 - P : Module.End ℚ_[p] (N → ℚ_[p])) := by
    apply le_antisymm
    · intro x hx
      refine ⟨x, ?_⟩
      change x - P x = x
      rw [LinearMap.mem_ker.mp hx, sub_zero]
    · rintro _ ⟨x, rfl⟩
      apply LinearMap.mem_ker.mpr
      change P (x - P x) = 0
      rw [map_sub, idem, sub_self]
  have fr : ∀ x, x ∈ LinearMap.range P ↔
      ∀ g ∈ residualGroup H, transposeDual H g x = x := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩ g hg
      exact fixed g hg y
    · exact fun hx => ⟨x, retr x hx⟩
  refine ⟨P, comm, fixed, retr, fr, complP, ?_⟩
  intro S B
  have eq : LinearMap.ker P = ⨆ i, S i := by
    rw [kerP, ← Submodule.map_top, ← cover, Submodule.map_iSup]
    apply le_antisymm
    · apply iSup_le
      intro i
      by_cases h : (W i).map (1 - P) = ⊥
      · rw [h]; exact bot_le
      · exact le_iSup S ⟨i, h⟩
    · apply iSup_le
      intro i
      exact le_iSup (fun j => (W j).map (1 - P)) i.val
  have cq : ∀ g x, (1 - P : Module.End ℚ_[p] (N → ℚ_[p])) (transposeDual H g x) =
      transposeDual H g ((1 - P : Module.End ℚ_[p] (N → ℚ_[p])) x) := by
    intro g x
    change transposeDual H g x - P (transposeDual H g x) = transposeDual H g (x - P x)
    rw [comm, map_sub]
  have si : ∀ i, simpleUnder (transposeDual H) ⊤ (S i) :=
    fun i => simpleImage324 (transposeDual H) (1 - P) cq (W i.val) (s i.val) i.property
  exact ⟨eq, si, exact_lattice324 H _ _ complP fr S eq si⟩

end Q473Plus.Exact
