import Q473.Group.InfiniteLine
import Q473Plus.Lie.Primes

namespace Q473Plus.Lie.Primes
open Q473.GroupTheory Subgroup
open scoped IsMulCommutative
universe u v

private theorem index_ker_of_finite_characters {A B Z : Type*} [Group A] [Group B] [CommGroup Z]
    [Finite B] (φ : A →* (B →* Z)) {F : Type*} [Field F]
    (χ : Z →* F) (hχ : Function.Injective χ) :
    φ.ker.index ≤ Nat.card B := by
  classical
  let := Fintype.ofFinite B
  let := finite_quotient_ker_of_characters φ χ hχ
  let := Fintype.ofFinite (A ⧸ φ.ker)
  have hinj : Function.Injective (fun a : A ⧸ φ.ker => χ.comp (QuotientGroup.kerLift φ a)) := by
    intro a b h
    apply QuotientGroup.kerLift_injective φ
    exact MonoidHom.ext fun x => hχ (DFunLike.congr_fun h x)
  have h := ((linearIndependent_monoidHom B F).comp _ hinj).fintype_card_le_finrank
  simpa only [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Module.finrank_pi] using h

section
variable {G K V : Type*} [Group G] [Group.IsSolvable G]
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

/-- When every abelian normal subgroup acts by scalars, the center of a
faithful solvable linear group has index at most n² (n²)!. -/
private theorem scalar_center_bound
    (ρ : G →* Module.End K V) (hρ : Function.Injective ρ)
    (hscalar : ∀ H : Subgroup G, H.Normal → IsMulCommutative H →
      ∀ z ∈ H, ∃ a : K, ρ z = a • (1 : Module.End K V)) :
    (center G).index ≤ (Module.finrank K V)^2 * ((Module.finrank K V)^2).factorial := by
  obtain ⟨hcentral, χ, hχ, hχscalar⟩ := scalar_center_data ρ hρ hscalar
  obtain ⟨N, hnormal, _, hcomm, hcentralizer⟩ :=
    exists_normal_centralizer_eq_center_of_solvable hcentral
  let : N.Normal := hnormal
  let := center_finiteIndex_of_scalar_normals ρ hρ hscalar
  obtain ⟨hfin,hdim⟩ := finite_central_quotient_and_relIndex_le_sq N hcomm hcentralizer ρ χ hχ hχscalar
  let := hfin
  have hker : (center G).relIndex (centralActionKernel N) ≤ (center G).relIndex N := by
    have h := index_ker_of_finite_characters (centralCommutatorHom N) χ hχ
    rw [centralCommutatorHom_ker,hcentralizer] at h
    exact h
  have hperm : (centralActionKernel N).index ≤ ((center G).relIndex N).factorial := by
    rw [centralActionKernel,Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have h := index_centralizer_le_factorial (N.map (QuotientGroup.mk' (center G)))
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk'] at h
    exact h
  rw [← Subgroup.relIndex_mul_index (center_le_centralActionKernel N)]
  exact Nat.mul_le_mul (hker.trans hdim) (hperm.trans (Nat.factorial_le hdim))

end

section
variable {b : ℕ} {G : Type u} [Group G] {K V : Type*}

/-- The quotient by the kernel has the same universe as the original group.
A finite-index subgroup preserving a line pulls back to one of equal index. -/
private theorem faithful_index_bound [Group.IsSolvable G]
    [Field K] [AddCommGroup V] [Module K V] (ρ : G →* Module.End K V)
    (h : ∀ (D : Type u) [Group D] [Group.IsSolvable D]
      (π : D →* Module.End K V), Function.Injective π →
      ∃ H : Subgroup D, H.FiniteIndex ∧ H.index ≤ b ∧
        ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, π g v = a • v) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ b ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, ρ g v = a • v := by
  obtain ⟨H, hindex, hbound, v, hv, hline⟩ :=
    h (G ⧸ ρ.ker) (QuotientGroup.lift ρ.ker ρ le_rfl)
      ((QuotientGroup.injective_lift_iff ρ.ker ρ le_rfl).mpr rfl)
  refine ⟨H.comap (QuotientGroup.mk' ρ.ker), ?_, ?_, v, hv, ?_⟩
  · rw [Subgroup.finiteIndex_iff,
      H.index_comap_of_surjective (QuotientGroup.mk'_surjective ρ.ker)]
    exact hindex.index_ne_zero
  · rwa [H.index_comap_of_surjective (QuotientGroup.mk'_surjective ρ.ker)]
  · intro g hg
    exact hline (QuotientGroup.mk' ρ.ker g) hg

/-- A common eigenline for a finite-index subgroup of a finite-index subgroup
gives a common eigenline for a finite-index subgroup of the original group. -/
private theorem restriction_index_bound
    [Semiring K] [AddCommMonoid V] [Module K V] (ρ : G →* Module.End K V)
    (H : Subgroup G) (W : Submodule K V)
    (hW : ∀ g ∈ H, ∀ v ∈ W, ρ g v ∈ W) (hH : H.FiniteIndex)
    (h : ∀ π : H →* Module.End K W, ∃ S : Subgroup H, S.FiniteIndex ∧ S.index ≤ b ∧
      ∃ v : W, v ≠ 0 ∧ ∀ g ∈ S, ∃ a : K, π g v = a • v) :
    ∃ S : Subgroup G, S.FiniteIndex ∧ S.index ≤ H.index * b ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ S, ∃ a : K, ρ g v = a • v := by
  obtain ⟨S, hS, hb, v, hv, heigen⟩ := h (restrictToInvariantSubmodule ρ H W hW)
  have hrel : (S.map H.subtype).relIndex H = S.index := by
      change ((S.map H.subtype).comap H.subtype).index = S.index
      rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  refine ⟨S.map H.subtype, ?_, ?_, (v : V), fun hz => hv (Subtype.ext hz), ?_⟩
  · rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index (H.map_subtype_le S), hrel]
    exact mul_ne_zero hS.index_ne_zero hH.index_ne_zero
  · rw [← Subgroup.relIndex_mul_index (H.map_subtype_le S), hrel, Nat.mul_comm S.index]
    exact Nat.mul_le_mul_left H.index hb
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha⟩ := heigen g hg
    exact ⟨a, congrArg (fun x : W => (x : V)) ha⟩
end

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Every solvable group acting linearly on a nonzero space of
dimension at most n has a subgroup of uniformly bounded index preserving a line. -/
private theorem bounded_line_aux (n : ℕ) :
    ∀ {G : Type u} [Group G] [Group.IsSolvable G]
      {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
      (ρ : G →* Module.End K V), Module.finrank K V ≤ n →
      ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ solvableLineBound n ∧
        ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, ρ g v = a • v := by
  classical
  induction n with
  | zero =>
    intro G _ _ V _ _ _ _ ρ hdim
    have hpos : 0 < Module.finrank K V := Module.finrank_pos
    exact (not_lt_of_ge hdim hpos).elim
  | succ n ih =>
    intro G _ _ V _ _ _ _ ρ hdim
    apply faithful_index_bound ρ
    intro D _ _ π hπ
    by_cases hscalar : ∀ H : Subgroup D, H.Normal → IsMulCommutative H →
        ∀ z ∈ H, ∃ a : K, π z = a • (1 : Module.End K V)
    · have hindex := scalar_center_bound π hπ hscalar
      have hsquare : (Module.finrank K V)^2 ≤ (n + 1)^2 := Nat.pow_le_pow_left hdim 2
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨Subgroup.center D, center_finiteIndex_of_scalar_normals π hπ hscalar, ?_, v, hv, ?_⟩
      · rw [solvableLineBound]
        exact le_max_of_le_left (hindex.trans (Nat.mul_le_mul hsquare (Nat.factorial_le hsquare)))
      · intro g hg
        obtain ⟨a, ha⟩ := hscalar (Subgroup.center D) inferInstance inferInstance g hg
        exact ⟨a, by rw [ha]; rfl⟩
    · push Not at hscalar
      obtain ⟨A, hnormal, hcomm, hproper⟩ := hscalar
      let : A.Normal := hnormal
      let : IsMulCommutative A := hcomm
      obtain ⟨v, χ, hv, heigen⟩ :=
        exists_eigencharacter_of_abelian_subgroup π A (fun g h => mul_comm g h)
      obtain ⟨hne, htop⟩ := weightSpace_nontrivial_proper π A χ v hv heigen hproper
      let : Nontrivial (weightSpace π A χ) := Submodule.nontrivial_iff_ne_bot.mpr hne
      have hsmaller : Module.finrank K (weightSpace π A χ) ≤ n :=
        Nat.le_of_lt_succ ((Submodule.finrank_lt htop).trans_le hdim)
      have hindex : (weightStabilizer A χ).index ≤ n + 1 :=
        (weightStabilizer_index_eq A χ).trans_le
          ((conjugateWeight_natCard_le π A χ v hv heigen).trans hdim)
      obtain ⟨S, hf, hS, w, hw, hline⟩ := restriction_index_bound (b := solvableLineBound n) π
        (weightStabilizer A χ) (weightSpace π A χ)
        (fun g hg => weightSpace_stable π A χ g (mem_weightStabilizer_iff.mp hg))
        (weightStabilizer_finiteIndex π A χ v hv heigen) (fun τ => ih τ hsmaller)
      refine ⟨S, hf, ?_, w, hw, hline⟩
      rw [solvableLineBound]
      exact le_max_of_le_right (hS.trans (Nat.mul_le_mul_right _ hindex))

/-- The invariant-line lemma of Section 7, with no finiteness assumption on the acting group. -/
theorem infinite_solvable_line (n : ℕ) {G : Type u} [Group G] [Group.IsSolvable G]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (ρ : G →* Module.End K V) (hdim : Module.finrank K V ≤ n) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ n^2 * (n^2).factorial ∧
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, ∃ a : K, ρ g v = a • v := by
  rw [← solvableLineBound_eq]
  exact bounded_line_aux n ρ hdim

end Q473Plus.Lie.Primes
