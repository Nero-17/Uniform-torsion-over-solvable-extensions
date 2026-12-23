import Mathlib
namespace D11Fixed
-- s11_2638_apply_conditional 3f1431105f0bbd3960d105cfb7eb129325c5dde4cb5ae4ac8f849ac4eb8328a5

namespace Q473.CE74

/-- P is the compact projected image with its analytic topology, A the
positive-dimensional adjoint factor with its Zariski topology. The
zero-dimensional analytic image has open singletons. -/
theorem noMissingFactor2638 {I : Type*} (missing : I → Prop)
    (P A : I → Type*) [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, T1Space (A i)] [∀ i, Infinite (A i)]
    (incl : ∀ i, P i → A i) (dense : ∀ i, DenseRange (incl i))
    (zeroDim : ∀ i, missing i → ∀ x : P i, IsOpen ({x} : Set (P i))) :
    ∀ i, ¬ missing i := by
  intro i hi
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : P i => ({x} : Set (P i))) (zeroDim i hi)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, rfl⟩)
  have hfin : (Set.univ : Set (P i)).Finite := by
    apply t.finite_toSet.subset
    intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hy', hxy⟩ := Set.mem_iUnion.mp hy
    exact (show x = y from hxy) ▸ hy'
  have hr : (Set.range (incl i)).Finite := by
    simpa using hfin.image (incl i)
  apply Set.infinite_univ (α := A i)
  apply hr.subset
  intro x _
  have hx : x ∈ closure (Set.range (incl i)) := dense i x
  rwa [hr.isClosed.closure_eq] at hx

end Q473.CE74

-- s11_2650_apply_pair_a c92d4457354dd979ece2f7e74415bbe5a2622435e609157ca01720d6cc4dc429

namespace Q473.CE74.Apply2650A

/-- W is the union of H-translates of the exponential chart.
C j denotes H U_j, with the closed neighbourhood basis interface. -/
theorem eventual_inter {G E : Type} [TopologicalSpace G]
    (N H W : Set G) (C : ℕ → Set G) (k : IsCompact N)
    (o : IsOpen W) (hw : H ⊆ W)
    (LN LH : Set E) (inc : LN ⊆ LH) (expAt : G → E → G)
    (chart : ∀ x ∈ N, x ∈ W → ∃ h ∈ H, ∃ v ∈ LN, x = expAt h v)
    (expH : ∀ h ∈ H, ∀ v ∈ LH, expAt h v ∈ H)
    (cl : ∀ j, IsClosed (C j)) (dec : Antitone C)
    (sep : (⋂ j, C j) = H) :
    ∃ m : ℕ, ∀ j ≥ m, N ∩ C j = N ∩ H := by
  classical
  let O : ℕ → Set G := fun j => W ∪ (C j)ᶜ
  have cov : N ⊆ ⋃ j, O j := by
    intro x _
    by_cases hx : x ∈ W
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
    by_contra h
    apply hx
    apply hw
    rw [← sep]
    apply Set.mem_iInter.mpr
    intro j
    by_contra hj
    exact h (Set.mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  obtain ⟨s, hs⟩ := k.elim_finite_subcover O
    (fun j => o.union (cl j).isOpen_compl) cov
  refine ⟨s.sup id, ?_⟩
  intro j hj
  apply Set.Subset.antisymm
  · rintro x ⟨hn, hc⟩
    obtain ⟨i, hi, ho⟩ := Set.mem_iUnion₂.mp (hs hn)
    have hij : i ≤ j := le_trans (Finset.le_sup (f := id) hi) hj
    have hx : x ∈ W := Or.resolve_right ho (fun h => h (dec hij hc))
    obtain ⟨a, ha, v, hv, rfl⟩ := chart x hn hx
    exact ⟨hn, expH a ha v (inc hv)⟩
  · rintro x ⟨hn, hh⟩
    rw [← sep] at hh
    exact ⟨hn, Set.mem_iInter.mp hh j⟩

end Q473.CE74.Apply2650A
-- s11_2650_apply_pair_b efd28839040dd1b33e65f23cac86c7ec0ac21e294577be7dcb0400950ede875b

namespace Q473.CE74.Apply2650B

variable {G : Type*} [Group G]

/-- The ambient group is the open stabilizer. C denotes H U_j.
Representatives in B enumerate the entire slice. -/
theorem kernel_iff (B C : Subgroup G) (x : G) :
    (∀ b ∈ B, (↑(x * b) : G ⧸ C) = (↑b : G ⧸ C)) ↔
      ∀ b ∈ B, b⁻¹ * x * b ∈ C := by
  constructor
  · intro h b hb
    have t : b⁻¹ * (x * b) ∈ C := QuotientGroup.eq.mp (h b hb).symm
    rwa [← mul_assoc] at t
  · intro h b hb
    symm
    apply QuotientGroup.eq.mpr
    rw [← mul_assoc]
    exact h b hb

theorem trivial_on_slices (N B H : Subgroup G) [N.Normal]
    (C : ℕ → Subgroup G) (incl : ∀ j, H ≤ C j)
    (small : N ⊓ B ≤ H) (x : G) (hx : x ∈ N ⊓ B) :
    ∀ j, ∀ b ∈ B, (↑(x * b) : G ⧸ C j) = (↑b : G ⧸ C j) := by
  intro j
  apply (kernel_iff B (C j) x).mpr
  intro b hb
  apply incl j
  apply small
  refine ⟨?_, B.mul_mem (B.mul_mem (B.inv_mem hb) hx.2) hb⟩
  have hconj := (inferInstance : N.Normal).conj_mem x hx.1 b⁻¹
  rw [inv_inv] at hconj
  exact hconj

end Q473.CE74.Apply2650B
-- s11_2650_local_conditional 8aa7864504ab6c4800363133a1cb1f373f596b7e550108df7844221d3aceab06
namespace Q473.CE74.Local2650
open Set

/-- Support of the largest ideal, in the finite simple-factor decomposition.
A rational factor can split into several local ones. -/
theorem support {I J G : Type*} [Finite I] [TopologicalSpace G]
    (inside : I → Prop) (missing : ∃ i, ¬ inside i)
    (rat : I → J) (act : G → Equiv.Perm I) (H : Set G)
    (transport : ∀ g ∈ H, ∀ i, inside (act g i) ↔ inside i)
    (loc : ∀ i j, IsOpen {g | act g i = j})
    (betti : Set G) (perm : G → Equiv.Perm J)
    (compat : ∀ g ∈ betti, ∀ i, rat (act g i) = perm g (rat i))
    (dense : {g | ∀ i, inside (act g i) ↔ inside i} ⊆
      closure (betti ∩ {g | ∀ i, inside (act g i) ↔ inside i})) :
    let n := {i | inside i}
    let a := rat '' nᶜ
    let stab := {g | ∀ i, inside (act g i) ↔ inside i}
    n ≠ univ ∧ H ⊆ stab ∧ IsOpen stab ∧ a.Nonempty ∧
      ∀ g ∈ stab, ∀ i, rat i ∈ a → rat (act g i) ∈ a := by
  intro n a stab
  obtain ⟨k,hk⟩ := missing
  refine ⟨fun e => hk (show k ∈ n from e.symm ▸ mem_univ k), fun _ hg => transport _ hg, ?_,
    ⟨rat k,k,hk,rfl⟩, ?_⟩
  · have eq : stab = ⋂ i, ⋃ j : {j // inside j ↔ inside i}, {g | act g i = j.val} := by
      ext g
      simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
      constructor
      · exact fun h i => ⟨⟨act g i,h i⟩,rfl⟩
      · intro h i
        obtain ⟨j,hj⟩ := h i
        rw [hj]
        exact j.property
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_iUnion fun j => loc i j.val
  · intro g hg i hi
    obtain ⟨j,hj,e⟩ := hi
    obtain ⟨b,hb,hbet,hs⟩ := (mem_closure_iff.mp (dense hg)) _ (loc i (act g i)) rfl
    change act b i = act g i at hb
    refine ⟨act b j, fun h => hj ((hs j).mp h), ?_⟩
    rw [← hb, compat b hbet, compat b hbet, e]

/-- A kernel vector centralises the retained summand. Its complementary
component already centralises it by the direct ideal decomposition. -/
theorem kernel {L : Type*} [AddCommGroup L] (br : L → L → L)
    (add : ∀ x y z, br (x+y) z = br x z + br y z)
    (A B n ker : Set L) (split : ∀ x, ∃ a ∈ A, ∃ b ∈ B, x = a+b)
    (comm : ∀ b ∈ B, ∀ z ∈ A, br b z = 0)
    (center : ∀ a ∈ A, (∀ z ∈ A, br a z = 0) → a = 0)
    (discard : B ⊆ n) (kills : ∀ x ∈ ker, ∀ z ∈ A, br x z = 0) :
    ker ⊆ n := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := split x
  have h := center a ha fun z hz => by
    simpa only [add, comm b hb z hz, add_zero] using kills (a+b) hx z hz
  rw [h,zero_add]
  exact discard hb

end Q473.CE74.Local2650

open Q473.CE74 Set

-- In the simple ideal decomposition, Lie Δ and m_Qp have the same support.
theorem fullLie {I L : Type} (F : I → Set L) (D M : Set L)
    (le : D ⊆ M) (span : ∀ T : Set L, T = D → (∀ i, F i ⊆ T) → M ⊆ T)
    (P A : I → Type) [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, T1Space (A i)] [∀ i, Infinite (A i)]
    (incl : ∀ i, P i → A i) (dense : ∀ i, DenseRange (incl i))
    (zeroDim : ∀ i, ¬ F i ⊆ D → ∀ x : P i, IsOpen ({x} : Set (P i))) :
    D = M := by
  have h := noMissingFactor2638 (fun i => ¬ F i ⊆ D) P A incl dense zeroDim
  exact Set.Subset.antisymm le (span D rfl fun i => not_not.mp (h i))

-- Use the very same Lie support to detect a factor outside Lie H.
theorem outside {I L : Type} (F : I → Set L) (D M LH : Set L)
    (full : D = M) (proper : ¬ D ⊆ LH)
    (gen : (∀ i, F i ⊆ LH) → M ⊆ LH) : ∃ i, ¬ F i ⊆ LH := by
  by_contra! h
  apply proper
  rw [full]
  exact gen h

theorem shrink {G : Type} [TopologicalSpace G] [CompactSpace G]
    (C : ℕ → Set G) (H S : Set G) (o : IsOpen S) (hs : H ⊆ S)
    (cl : ∀ i, IsClosed (C i)) (dec : Antitone C) (sep : (⋂ i, C i) = H) :
    ∃ m, ∀ j ≥ m, C j ⊆ S := by
  classical
  let U := fun i => S ∪ (C i)ᶜ
  have cov : (Set.univ : Set G) ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : x ∈ S
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
    by_contra h
    apply hx
    apply hs
    rw [← sep]
    exact Set.mem_iInter.mpr fun i => by
      by_contra hi
      exact h (Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩)
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover U
    (fun i => o.union (cl i).isOpen_compl) cov
  refine ⟨s.sup id, ?_⟩
  intro j hj x hx
  obtain ⟨i, hi, he⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ x))
  exact Or.resolve_right he (fun hn => hn (dec (le_trans (Finset.le_sup (f := id) hi) hj) hx))

-- N is only required to be normal under the stabilizer, not under Δ.
theorem fixedLevel {G L : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup L] (N H : Subgroup G) (C : ℕ → Subgroup G)
    (S W : Set G) (openS : IsOpen S) (hs : (H : Set G) ⊆ S)
    (normal : ∀ b ∈ S, ∀ x ∈ N, b⁻¹ * x * b ∈ N)
    (k : IsCompact (N : Set G)) (o : IsOpen W) (hw : (H : Set G) ⊆ W)
    (br : L → L → L) (add : ∀ x y z, br (x+y) z = br x z + br y z)
    (A B n ker LH : Set L) (split : ∀ x, ∃ a ∈ A, ∃ b ∈ B, x = a+b)
    (comm : ∀ b ∈ B, ∀ z ∈ A, br b z = 0)
    (center : ∀ a ∈ A, (∀ z ∈ A, br a z = 0) → a = 0)
    (discard : B ⊆ n) (kills : ∀ x ∈ ker, ∀ z ∈ A, br x z = 0)
    (hn : n ⊆ LH) (expAt : G → L → G)
    (chart : ∀ x ∈ N, x ∈ W → ∃ h ∈ H, ∃ v ∈ ker, x = expAt h v)
    (expH : ∀ h ∈ H, ∀ v ∈ LH, expAt h v ∈ H)
    (cl : ∀ j, IsClosed (C j : Set G)) (dec : Antitone C)
    (sep : (⋂ j, (C j : Set G)) = (H : Set G)) :
    ker ⊆ n ∧ ∃ b : ℕ, (C b : Set G) ⊆ S ∧
      (N : Set G) ∩ C b = (N : Set G) ∩ H ∧
      ∀ j ≥ b, (C j).index = (C j).relIndex (C b) * (C b).index ∧
        ∀ x ∈ N ⊓ C b, ∀ y ∈ C b, (↑(x * y) : G ⧸ C j) = (↑y : G ⧸ C j) := by
  have hker := Local2650.kernel br add A B n ker split comm center discard kills
  have anti : Antitone (fun j => (C j : Set G)) := fun _ _ h => dec h
  obtain ⟨m, hm⟩ := shrink _ _ _ openS hs cl anti sep
  obtain ⟨r, hr⟩ := Apply2650A.eventual_inter N H W _ k o hw ker LH
    (hker.trans hn) expAt chart expH cl anti sep
  let b := max m r
  have hb := hm b (le_max_left _ _)
  have he := hr b (le_max_right _ _)
  refine ⟨hker, b, hb, he, ?_⟩
  intro j hj
  refine ⟨(Subgroup.relIndex_mul_index (dec hj)).symm, ?_⟩
  intro x hx
  apply (Apply2650B.kernel_iff (C b) (C j) x).mpr
  intro y hy
  have hyx : y⁻¹ * x * y ∈ (N : Set G) ∩ C b :=
    ⟨normal y (hb hy) x hx.1, (C b).mul_mem ((C b).mul_mem ((C b).inv_mem hy) hx.2) hy⟩
  rw [he] at hyx
  have hh : y⁻¹ * x * y ∈ (H : Set G) := hyx.2
  rw [← sep] at hh
  exact Set.mem_iInter.mp hh j

end D11Fixed

namespace D11Fixed
open Q473.CE74 Set

theorem fixedSupport {I J L G : Type} [Finite I] [TopologicalSpace G]
    (F : I → Set L) (D M LH : Set L) (le : D ⊆ M)
    (gen : ∀ T ∈ ({D, LH} : Set (Set L)), (∀ i, F i ⊆ T) → M ⊆ T)
    (proper : ¬ D ⊆ LH)
    (P A : I → Type) [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, T1Space (A i)] [∀ i, Infinite (A i)]
    (incl : ∀ i, P i → A i) (dense : ∀ i, DenseRange (incl i))
    (zeroDim : ∀ i, ¬ F i ⊆ D → ∀ x : P i, IsOpen ({x} : Set (P i)))
    (rat : I → J) (act : G → Equiv.Perm I) (H : Set G)
    (transport : ∀ g ∈ H, ∀ i, F (act g i) ⊆ LH ↔ F i ⊆ LH)
    (loc : ∀ i j, IsOpen {g | act g i = j})
    (betti : Set G) (perm : G → Equiv.Perm J)
    (compat : ∀ g ∈ betti, ∀ i, rat (act g i) = perm g (rat i))
    (bd : {g | ∀ i, F (act g i) ⊆ LH ↔ F i ⊆ LH} ⊆
      closure (betti ∩ {g | ∀ i, F (act g i) ⊆ LH ↔ F i ⊆ LH})) :
    let n := {i | F i ⊆ LH}
    let a := rat '' nᶜ
    let stab := {g | ∀ i, F (act g i) ⊆ LH ↔ F i ⊆ LH}
    D = M ∧ n ≠ univ ∧ H ⊆ stab ∧ IsOpen stab ∧ a.Nonempty ∧
      ∀ g ∈ stab, ∀ i, rat i ∈ a → rat (act g i) ∈ a := by
  have eq := fullLie F D M le (fun T h => gen T (by simp [h])) P A incl dense zeroDim
  have miss := outside F D M LH eq proper (gen LH (by simp))
  exact ⟨eq, Local2650.support (fun i => F i ⊆ LH) miss rat act H transport loc betti perm compat bd⟩

end D11Fixed
