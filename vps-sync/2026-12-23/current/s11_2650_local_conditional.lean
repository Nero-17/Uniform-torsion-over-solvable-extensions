import Mathlib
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
