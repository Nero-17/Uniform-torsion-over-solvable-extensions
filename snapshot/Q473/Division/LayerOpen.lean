import Q473.Division.RangeTower

/-! # Open and closed kernels of the geometric division layers -/

namespace Q473.Division

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Each layer of a subgroup embeds in the corresponding geometric layer. -/
instance rangeLayer_finite (S : AddSubgroup A) (p n : ℕ) [Finite (geomLayer A p n)] :
    Finite (rangeLayer S p n) :=
  Finite.of_injective (rangeInclusion S p n) (rangeInclusion S p n).injective

/-- An element fixing a higher layer fixes every lower layer. -/
theorem geomLayerAction_ker_antitone (G A : Type*) [Group G] [AddCommGroup A]
    [DistribMulAction G A] (p : ℕ) :
    Antitone (fun n => (geomLayerAction G A p n).ker) := by
  intro m n hmn g hg
  have hfix : geomLayerAction G A p n g = 1 := MonoidHom.mem_ker.mp hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  have hx : p ^ (n + 1) • x.val = 0 := by
    obtain ⟨k, hk⟩ := pow_dvd_pow p (Nat.succ_le_succ hmn)
    rw [hk, Nat.mul_comm, mul_smul, x.property, smul_zero]
  exact Subtype.ext (congrArg
    (fun σ : Equiv.Perm (geomLayer A p n) => (σ ⟨x.val, hx⟩).val) hfix)

/-- The geometric kernel is the intersection of its point stabilizers. -/
theorem geomLayerAction_ker_isOpen (G A : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup A] [DistribMulAction G A] (p n : ℕ) [Finite (geomLayer A p n)]
    (hopen : ∀ x : A, IsOpen {g : G | g • x = x}) :
    IsOpen ((geomLayerAction G A p n).ker : Set G) := by
  have hker : ((geomLayerAction G A p n).ker : Set G) =
      ⋂ x : geomLayer A p n, {g : G | g • x.val = x.val} := by
    ext g
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter]
    exact ⟨fun h x => congrArg (fun σ : Equiv.Perm (geomLayer A p n) => (σ x).val) h,
      fun h => Equiv.ext fun x => Subtype.ext (h x)⟩
  rw [hker]
  exact isOpen_iInter_of_finite fun x => hopen x.val

theorem geomLayerAction_ker_isClosed (G A : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup A] [DistribMulAction G A]
    (p n : ℕ) [Finite (geomLayer A p n)]
    (hopen : ∀ x : A, IsOpen {g : G | g • x = x}) :
    IsClosed ((geomLayerAction G A p n).ker : Set G) :=
  Subgroup.isClosed_of_isOpen _ (geomLayerAction_ker_isOpen G A p n hopen)

variable [TopologicalSpace G] (H : Subgroup G) (S : AddSubgroup A)
    (hS : ∀ s ∈ H, ∀ x ∈ S, s • x ∈ S) (p n : ℕ) [Finite (geomLayer A p n)]

/-- Point stabilizers in the subgroup are preimages under its inclusion. -/
theorem rangeLayerAction_ker_isOpen (hopen : ∀ x : A, IsOpen {g : G | g • x = x}) :
    IsOpen ((rangeLayerAction H S hS p n).ker : Set H) := by
  have hker : ((rangeLayerAction H S hS p n).ker : Set H) =
      ⋂ x : rangeLayer S p n, {s : H | (s : G) • x.val = x.val} := by
    ext s
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter]
    exact ⟨fun h x => congrArg (fun σ : Equiv.Perm (rangeLayer S p n) => (σ x).val) h,
      fun h => Equiv.ext fun x => Subtype.ext (h x)⟩
  rw [hker]
  apply isOpen_iInter_of_finite
  intro x
  exact (hopen x.val).preimage (continuous_subtype_val : Continuous (fun s : H => (s : G)))

theorem rangeLayerAction_ker_isClosed [IsTopologicalGroup G]
    (hopen : ∀ x : A, IsOpen {g : G | g • x = x}) :
    IsClosed ((rangeLayerAction H S hS p n).ker : Set H) :=
  Subgroup.isClosed_of_isOpen _ (rangeLayerAction_ker_isOpen H S hS p n hopen)

end Q473.Division
