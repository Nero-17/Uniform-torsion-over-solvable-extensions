import Mathlib

namespace Q473.CE74.BranchFibers2532

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  [Module.Finite A B]

theorem separate_pair (P Q : Ideal B) [Q.IsPrime] (hne : ¬ P ≤ Q) :
    ∃ a : A, a ≠ 0 ∧ algebraMap A B a ∈ P ⊔ Q := by
  obtain ⟨x, hx, hxQ⟩ := SetLike.not_le_iff_exists.mp hne
  have hn : P.map (Ideal.Quotient.mk Q) ≠ ⊥ := by
    intro he
    have hm := Ideal.mem_map_of_mem (Ideal.Quotient.mk Q) hx
    rw [he, Ideal.mem_bot] at hm
    exact hxQ (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  obtain ⟨a, ha, ha0⟩ := ((P.map (Ideal.Quotient.mk Q)).under A).ne_bot_iff.mp (Ideal.under_ne_bot A hn)
  change Ideal.Quotient.mk Q (algebraMap A B a) ∈ P.map (Ideal.Quotient.mk Q) at ha
  exact ⟨a, ha0, Ideal.mem_quotient_iff_mem_sup.mp ha⟩

theorem common_disjoint {ι : Type*} [Fintype ι] (P : ι → Ideal B)
    (prime : ∀ i, (P i).IsPrime) (apart : ∀ i j, i ≠ j → ¬ P i ≤ P j) :
    ∃ a : A, a ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ∧
      ∀ J : Ideal B, algebraMap A B a ∉ J →
        ∀ i j, P i ≤ J → P j ≤ J → i = j := by
  classical
  have pair : ∀ u : ι × ι, ∃ a : A, a ≠ 0 ∧
      (u.1 ≠ u.2 → algebraMap A B a ∈ P u.1 ⊔ P u.2) := by
    intro u
    by_cases h : u.1 = u.2
    · exact ⟨1, one_ne_zero, fun hn => (hn h).elim⟩
    haveI := prime u.2
    obtain ⟨a, ha, hm⟩ := separate_pair (A := A) (P u.1) (P u.2) (apart _ _ h)
    exact ⟨a, ha, fun _ => hm⟩
  choose a ha hm using pair
  have hn : (∏ u, a u) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun u _ => ha u)
  refine ⟨_, hn, (PrimeSpectrum.basicOpen _).isOpen.dense ?_, ?_⟩
  · exact ⟨⟨⊥, inferInstance⟩, hn⟩
  · intro J hJ i j hi hj
    by_contra h
    apply hJ
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ (i,j))
    rw [hr, map_mul]
    exact J.mul_mem_right _ ((sup_le hi hj) (hm (i,j) h))

end Q473.CE74.BranchFibers2532

namespace Q473.CE74.BranchFibers2532
open Filter Topology

theorem generic_degree (K L Ω : Type*) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [IsAlgClosed Ω]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Nat.card (L →ₐ[K] Ω) = Module.finrank K L := by
  rw [← Fintype.card_eq_nat_card, AlgHom.card]

theorem generic_stability {X : Type*} [TopologicalSpace X] {η : X}
    (hη : IsGenericPoint η Set.univ) {s : Set X} (hs : IsConstructible s) :
    ∀ᶠ x in 𝓝 η, (x ∈ s ↔ η ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases h : η ∈ U
    · filter_upwards [ho.mem_nhds h] with x hx using iff_of_true hx h
    · exact Eventually.of_forall fun x => iff_of_false
        (fun hx => h ((hη.mem_open_set_iff ho).mpr ⟨x, Set.mem_univ _, hx⟩)) h
  | union s hs t ht ih jh =>
    filter_upwards [ih, jh] with x hx hy using or_congr hx hy
  | compl s hs ih =>
    filter_upwards [ih] with x hx using not_congr hx

theorem generic_cardinality_open {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {η : X} (hη : IsGenericPoint η Set.univ) (points : X → Type*)
    [∀ x, Finite (points x)] (d : ℕ) (hd : Nat.card (points η) = d)
    (lower : IsConstructible {x | d ≤ Nat.card (points x)})
    (upper : IsConstructible {x | d + 1 ≤ Nat.card (points x)}) :
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, Nat.card (points x) = d := by
  have h : ∀ᶠ x in 𝓝 η, Nat.card (points x) = d := by
    filter_upwards [generic_stability hη lower, generic_stability hη upper] with x hx hy
    change d ≤ Nat.card (points x) ↔ d ≤ Nat.card (points η) at hx
    change d + 1 ≤ Nat.card (points x) ↔ d + 1 ≤ Nat.card (points η) at hy
    omega
  obtain ⟨U, hU, ho, hmem⟩ := mem_nhds_iff.mp h
  exact ⟨U, ho, ho.dense ⟨η, hmem⟩, fun _ hx => hU hx⟩

theorem tuple_image_constructible {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : f.FinitePresentation) (b : T) :
    IsConstructible (PrimeSpectrum.comap f '' (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum T))) :=
  PrimeSpectrum.isConstructible_comap_image hf PrimeSpectrum.isConstructible_basicOpen

end Q473.CE74.BranchFibers2532

namespace Q473.CE74.BranchFibers2532
open TensorProduct Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {R T C : Type*} [CommRing R] [CommRing T] [CommRing C]
  [Algebra R T] [Algebra R C]

theorem lift_prime [Module.Finite R T] (p : PrimeSpectrum R)
    (q : PrimeSpectrum T) (hq : PrimeSpectrum.comap (algebraMap R T) q = p)
    (Ω : Type*) [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    (hΩ : RingHom.ker (algebraMap R Ω) = p.asIdeal) :
    ∃ f : T →ₐ[R] Ω, ∀ t, f t = 0 ↔ t ∈ q.asIdeal := by
  haveI : q.asIdeal.LiesOver p.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hq.symm⟩
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  have hu : p.asIdeal.primeCompl ≤ (IsUnit.submonoid Ω).comap (algebraMap R Ω) := by
    intro r hr
    change IsUnit (algebraMap R Ω r)
    rw [isUnit_iff_ne_zero]
    exact fun h => hr (hΩ ▸ (show r ∈ RingHom.ker (algebraMap R Ω) from h))
  let j := Ideal.ResidueField.lift p.asIdeal (algebraMap R Ω) hΩ.ge hu
  letI := j.toAlgebra
  haveI : IsScalarTower R p.asIdeal.ResidueField Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    exact (Ideal.ResidueField.lift_algebraMap p.asIdeal (algebraMap R Ω) hΩ.ge hu r).symm
  let e : q.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField] Ω := IsAlgClosed.lift
  let f := (e.restrictScalars R).comp (IsScalarTower.toAlgHom R T q.asIdeal.ResidueField)
  refine ⟨f, fun t => ?_⟩
  change e (algebraMap T q.asIdeal.ResidueField t) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ideal.algebraMap_residueField_eq_zero]

variable (R C) in
abbrev projection {n : ℕ} (i : Fin n) : C →ₐ[R] (⨂[R] _ : Fin n, C) :=
  PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Fin n => C) i

theorem tuple_lift {n : ℕ} (f : Fin n → (C →ₐ[R] T)) :
    ∃ g : (⨂[R] _ : Fin n, C) →ₐ[R] T, ∀ i c, g (projection R C i c) = f i c := by
  let m := (MultilinearMap.mkPiAlgebra R (Fin n) T).compLinearMap (fun i => (f i).toLinearMap)
  have h1 : m 1 = 1 := by simp [m, MultilinearMap.mkPiAlgebra_apply]
  have hm : ∀ x y, m (x * y) = m x * m y := by
    intro x y
    simp [m, MultilinearMap.mkPiAlgebra_apply, Finset.prod_mul_distrib]
  refine ⟨PiTensorProduct.liftAlgHom m h1 hm, fun i c => ?_⟩
  change PiTensorProduct.lift m (PiTensorProduct.tprod R (Pi.mulSingle i c)) = _
  rw [PiTensorProduct.lift.tprod]
  change ∏ j, f j ((Pi.mulSingle i c : Fin n → C) j) = f i c
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · simp

variable (R C) in
def distinctLocus (n : ℕ) : Set (PrimeSpectrum (⨂[R] _ : Fin n, C)) :=
  {q | ∀ i j : Fin n, i ≠ j → ∃ c : C,
    projection R C i c - projection R C j c ∉ q.asIdeal}

variable (R C) in
theorem distinct_open (n : ℕ) : IsOpen (distinctLocus R C n) := by
  unfold distinctLocus
  simp only [Set.setOf_forall, Set.setOf_exists]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  apply isOpen_iUnion
  intro c
  exact (PrimeSpectrum.basicOpen (projection R C i c - projection R C j c)).isOpen

variable (R C) in
def multiple (n : ℕ) : Set (PrimeSpectrum R) :=
  PrimeSpectrum.comap (algebraMap R (⨂[R] _ : Fin n, C)) '' distinctLocus R C n

variable [Module.Finite R C]

variable (R C) in
theorem multiple_constructible [IsNoetherianRing R] (n : ℕ) :
    IsConstructible (multiple R C n) := by
  let T := ⨂[R] _ : Fin n, C
  haveI : Module.Finite R T := by unfold T; infer_instance
  haveI : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  have hp : Algebra.FinitePresentation R T :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact PrimeSpectrum.isConstructible_comap_image
    (RingHom.finitePresentation_algebraMap.mpr hp)
    ((TopologicalSpace.NoetherianSpace.isCompact (distinctLocus R C n)).isConstructible (distinct_open R C n))

variable (C) in
theorem multiple_iff (p : PrimeSpectrum R) (n : ℕ)
    (Ω : Type*) [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    (hΩ : RingHom.ker (algebraMap R Ω) = p.asIdeal) :
    p ∈ multiple R C n ↔ Nonempty (Fin n ↪ (C →ₐ[R] Ω)) := by
  classical
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨g, hg⟩ := lift_prime p q he Ω hΩ
    refine ⟨⟨fun i => g.comp (projection R C i), ?_⟩⟩
    intro i j hij
    by_contra hn
    obtain ⟨c, hc⟩ := hq i j hn
    apply hc
    rw [← hg, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hij c
  · rintro ⟨f⟩
    obtain ⟨g, hg⟩ := tuple_lift (fun i => f i)
    let q : PrimeSpectrum (⨂[R] _ : Fin n, C) := ⟨RingHom.ker g, RingHom.ker_isPrime g⟩
    refine ⟨q, ?_, ?_⟩
    · intro i j hij
      by_contra! h
      apply hij
      apply f.injective
      ext c
      have hz : g (projection R C i c - projection R C j c) = 0 := h c
      rwa [map_sub, hg, hg, sub_eq_zero] at hz
    · apply PrimeSpectrum.ext
      change Ideal.comap _ (RingHom.ker g) = _
      rw [← hΩ]
      ext r
      change g (algebraMap R _ r) = 0 ↔ algebraMap R Ω r = 0
      rw [g.commutes]

variable [IsDomain R] [IsDomain C]
variable (K L : Type*) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra C L] [IsFractionRing C L] [Algebra R L] [Algebra K L]
  [IsScalarTower R C L] [IsScalarTower R K L]

variable (R C) in
def generic_points (Ω : Type*) [Field Ω] [Algebra R Ω] [Algebra K Ω]
    [IsScalarTower R K Ω] : (L →ₐ[K] Ω) ≃ (C →ₐ[R] Ω) := by
  let res := fun f : L →ₐ[K] Ω =>
    (f.restrictScalars R).comp (IsScalarTower.toAlgHom R C L)
  apply Equiv.ofBijective res
  constructor
  · intro f g he
    have h : f.toRingHom = g.toRingHom := by
      apply IsFractionRing.ringHom_ext (A := C)
      intro c
      exact DFunLike.congr_fun he c
    exact DFunLike.ext _ _ fun x => DFunLike.congr_fun h x
  · intro f
    have inj : Function.Injective f.toRingHom := by
      apply (RingHom.injective_iff_ker_eq_bot _).mpr
      apply Ideal.eq_bot_of_under_eq_bot (R := R)
      ext r
      change f (algebraMap R C r) = 0 ↔ r = 0
      rw [f.commutes, IsScalarTower.algebraMap_apply R K Ω,
        map_eq_zero_iff _ (algebraMap K Ω).injective,
        map_eq_zero_iff _ (IsFractionRing.injective R K)]
    let g : L →+* Ω := IsFractionRing.lift inj
    have h : g.comp (algebraMap K L) = algebraMap K Ω := by
      apply IsFractionRing.ringHom_ext (A := R)
      intro r
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R C L]
      exact (IsFractionRing.lift_algebraMap inj _).trans (f.commutes r)
    refine ⟨⟨g, fun k => DFunLike.congr_fun h k⟩, ?_⟩
    exact DFunLike.ext _ _ fun c => IsFractionRing.lift_algebraMap inj c

theorem exact_size {X : Type*} {d : ℕ} (lo : Nonempty (Fin d ↪ X))
    (hi : ¬ Nonempty (Fin (d+1) ↪ X)) : Finite X ∧ Nat.card X = d := by
  classical
  have hf : Finite X := by
    by_contra h
    haveI : Infinite X := ⟨h⟩
    exact hi ⟨(Fin.valEmbedding (n := d+1)).trans (Infinite.natEmbedding X)⟩
  letI := Fintype.ofFinite X
  rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin] at lo hi
  exact ⟨hf, by rw [Nat.card_eq_fintype_card]; omega⟩

variable (R C) in
theorem geometric_fiber_degree [IsNoetherianRing R] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ Dense U ∧
      ∀ p ∈ U, ∀ (Ω : Type*) [Field Ω] [Algebra R Ω] [IsAlgClosed Ω],
      RingHom.ker (algebraMap R Ω) = p.asIdeal →
      Finite (C →ₐ[R] Ω) ∧ Nat.card (C →ₐ[R] Ω) = Module.finrank K L := by
  classical
  let η : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have hη : IsGenericPoint η Set.univ := by
    rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot
  let d := Module.finrank K L
  have test : ∀ n, η ∈ multiple R C n ↔ n ≤ d := by
    intro n
    suffices aux : ∀ (Ω : Type _) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω], η ∈ multiple R C n ↔ n ≤ d from aux (AlgebraicClosure K)
    intro Ω _ _ _
    letI : Algebra R Ω :=
      ((algebraMap K Ω).comp (algebraMap R K)).toAlgebra
    haveI : IsScalarTower R K Ω := .of_algebraMap_eq' rfl
    have hker : RingHom.ker (algebraMap R Ω) = η.asIdeal := by
      apply (RingHom.injective_iff_ker_eq_bot _).mp
      exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
    let e := generic_points R C K L Ω
    letI := Fintype.ofEquiv _ e
    rw [multiple_iff C η n Ω hker,
      Function.Embedding.nonempty_iff_card_le, Fintype.card_fin,
      ← Fintype.card_congr e, AlgHom.card]
  have hev : ∀ᶠ p in 𝓝 η, p ∈ multiple R C d ∧ p ∉ multiple R C (d+1) := by
    filter_upwards [generic_stability hη (multiple_constructible R C d),
      generic_stability hη (multiple_constructible R C (d+1))] with p h₁ h₂
    exact ⟨h₁.mpr ((test d).mpr le_rfl), fun h => Nat.not_succ_le_self d
      ((test (d+1)).mp (h₂.mp h))⟩
  obtain ⟨U, hU, ho, hmem⟩ := mem_nhds_iff.mp hev
  refine ⟨U, ho, ho.dense ⟨η, hmem⟩, ?_⟩
  intro p hp Ω _ _ _ hΩ
  exact exact_size ((multiple_iff C p d Ω hΩ).mp (hU hp).1)
    (fun h => (hU hp).2 ((multiple_iff C p (d+1) Ω hΩ).mpr h))

end
end Q473.CE74.BranchFibers2532

namespace Q473.CE74.BranchFibers2532

theorem simultaneous_open {X ι : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    [Finite ι] {η : X} (hη : IsGenericPoint η Set.univ)
    {V : Set X} (ho : IsOpen V) (hd : Dense V)
    (P : ι → X → Prop)
    (h : ∀ i, ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ x ∈ U, P i x) :
    ∃ W : Set X, IsOpen W ∧ Dense W ∧ W ⊆ V ∧ ∀ i, ∀ x ∈ W, P i x := by
  choose U hu hdu hp using h
  have hw := ho.inter (isOpen_iInter_of_finite hu)
  refine ⟨_, hw, hw.dense ⟨η, ?_, Set.mem_iInter.mpr ?_⟩,
    Set.inter_subset_left, fun i x hx => hp i x (Set.mem_iInter.mp hx.2 i)⟩
  · exact (hη.mem_open_set_iff ho).mpr (by simpa using hd.nonempty)
  · intro i
    exact (hη.mem_open_set_iff (hu i)).mpr (by simpa using (hdu i).nonempty)

end Q473.CE74.BranchFibers2532
