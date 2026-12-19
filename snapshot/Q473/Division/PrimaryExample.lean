import Q473.Division.Congruence

/-! Unbounded primary torsion over the solvable closure after rationalizing the first layer. -/

namespace Q473.Division

variable {p n : ℕ} {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Faithfulness on the ambient group is unnecessary when passing to the actual image. -/
theorem isPGroup_primary_action_range
    (hexp : ∀ x : M, p ^ (n + 1) • x = 0)
    (hfix : ∀ g : G, ∀ x : M, p • x = 0 → g • x = x) :
    IsPGroup p (MulAction.toPermHom G M).range := by
  rintro ⟨_, g, rfl⟩
  refine ⟨n, Subtype.ext ?_⟩
  change (MulAction.toPermHom G M g) ^ (p ^ n) = 1
  rw [← map_pow]
  exact Equiv.ext fun x => pow_smul_eq_self_of_fixes_p_torsion g (hfix g) n x (hexp x)

/-- At a finite level the permutation image is a finite solvable p-group. -/
theorem solvable_primary_action_range [Fact p.Prime] [Finite M]
    (hexp : ∀ x : M, p ^ (n + 1) • x = 0)
    (hfix : ∀ g : G, ∀ x : M, p • x = 0 → g • x = x) :
    Group.IsSolvable (MulAction.toPermHom G M).range := by
  let _ := (isPGroup_primary_action_range hexp hfix).isNilpotent
  infer_instance

/-- A single derived subgroup fixes all points of the given finite layer. -/
theorem exists_derivedSeries_fixes_primary_layer [Fact p.Prime] [Finite M]
    (hexp : ∀ x : M, p ^ (n + 1) • x = 0)
    (hfix : ∀ g : G, ∀ x : M, p • x = 0 → g • x = x) :
    ∃ h : ℕ, ∀ g ∈ Subgroup.derivedSeries G h, ∀ x : M, g • x = x := by
  obtain ⟨⟨h, hh⟩⟩ := solvable_primary_action_range hexp hfix
  have hle := Subgroup.map_derivedSeries_le_derivedSeries
    (MulAction.toPermHom G M).rangeRestrict h
  rw [hh, le_bot_iff, Subgroup.map_eq_bot_iff] at hle
  refine ⟨h, fun g hg x => ?_⟩
  have heq : (MulAction.toPermHom G M).rangeRestrict g = 1 := MonoidHom.mem_ker.mp (hle hg)
  exact congrArg (fun e : (MulAction.toPermHom G M).range => e.val x) heq

variable [Fact p.Prime] {T : ℕ → Type*} [∀ n, AddCommGroup (T n)]
    [∀ n, Finite (T n)] [∀ n, DistribMulAction G (T n)]
    {A : Type*} [AddCommGroup A] [DistribMulAction G A]

/-- Each layer has a point of exact order p^(n+1). Their images in the common
ambient group are distinct, and every such point is fixed at some derived level. -/
theorem infinite_primary_torsion_on_solvable_closure
    (ι : ∀ n, T n →+ A) (hinj : ∀ n, Function.Injective (ι n))
    (hequiv : ∀ n (g : G) (x : T n), ι n (g • x) = g • ι n x)
    (hexp : ∀ n (x : T n), p ^ (n + 1) • x = 0)
    (hfix : ∀ n (g : G) (x : T n), p • x = 0 → g • x = x)
    (hhigh : ∀ n, ∃ x : T n, p ^ n • x ≠ 0) :
    {x : A | (∃ k : ℕ, p ^ k • x = 0) ∧
      ∃ h : ℕ, ∀ g ∈ Subgroup.derivedSeries G h, g • x = x}.Infinite := by
  choose x hx using hhigh
  have hkill (n : ℕ) : p ^ (n + 1) • ι n (x n) = 0 := by
    rw [← map_nsmul, hexp, map_zero]
  have hne (m n : ℕ) (hlt : m < n) : ι m (x m) ≠ ι n (x n) := by
    intro heq
    have hdiv := (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hkill m)).trans
      (pow_dvd_pow p (Nat.succ_le_of_lt hlt))
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv
    rw [heq] at hz
    apply hx n
    apply hinj n
    rw [map_nsmul, map_zero, hz]
  have hinjective : Function.Injective (fun n => ι n (x n)) := by
    intro m n h
    exact le_antisymm (le_of_not_gt fun hlt => hne n m hlt h.symm)
      (le_of_not_gt fun hlt => hne m n hlt h)
  apply (Set.infinite_range_of_injective hinjective).mono
  rintro _ ⟨n, rfl⟩
  obtain ⟨h, hh⟩ := exists_derivedSeries_fixes_primary_layer (hexp n) (hfix n)
  refine ⟨⟨n + 1, hkill n⟩, h, fun g hg => ?_⟩
  rw [← hequiv, hh g hg]

/-- Transfer the preceding result to a rationality criterion, such as all coordinates
belonging to the maximal solvable extension. -/
theorem infinite_primary_torsion_of_derived_descent
    (ι : ∀ n, T n →+ A) (hinj : ∀ n, Function.Injective (ι n))
    (hequiv : ∀ n (g : G) (x : T n), ι n (g • x) = g • ι n x)
    (hexp : ∀ n (x : T n), p ^ (n + 1) • x = 0)
    (hfix : ∀ n (g : G) (x : T n), p • x = 0 → g • x = x)
    (hhigh : ∀ n, ∃ x : T n, p ^ n • x ≠ 0)
    (P : A → Prop)
    (hdescent : ∀ x : A, ∀ h : ℕ, (∀ g ∈ Subgroup.derivedSeries G h, g • x = x) → P x) :
    {x : A | (∃ k : ℕ, p ^ k • x = 0) ∧ P x}.Infinite := by
  apply (infinite_primary_torsion_on_solvable_closure ι hinj hequiv hexp hfix hhigh).mono
  rintro x ⟨htor, h, hx⟩
  exact ⟨htor, hdescent x h hx⟩

end Q473.Division
