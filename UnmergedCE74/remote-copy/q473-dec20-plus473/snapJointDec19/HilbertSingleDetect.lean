import Mathlib
namespace Q473Plus.Effect.Payload.HilbertSingle

variable {L A : Type} [Field L] [Fintype A] [DecidableEq A]

def detects (S : Submodule L (A → L)) (s : Finset A) : Prop :=
  ∀ x ∈ S, (∀ i ∈ s, x i = 0) → x = 0

theorem minimal_detects (S : Submodule L (A → L)) :
    ∃ s : Finset A, detects S s ∧ ∀ i ∈ s, ¬ detects S (s.erase i) := by
  classical
  have hex : ∃ n : ℕ, ∃ s : Finset A, detects S s ∧ s.card = n := by
    refine ⟨(Finset.univ : Finset A).card, Finset.univ, ?_, rfl⟩
    intro x _ hx
    funext i
    exact hx i (Finset.mem_univ i)
  obtain ⟨s, hs, hcard⟩ := Nat.find_spec hex
  refine ⟨s, hs, ?_⟩
  intro i hi he
  have hmin := Nat.find_min' hex
    (show ∃ t : Finset A, detects S t ∧ t.card = (s.erase i).card from
      ⟨s.erase i, he, rfl⟩)
  rw [← hcard] at hmin
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hi)) hmin

variable (S : Submodule L (A → L))

theorem delta_vector (s : Finset A) (hs : detects S s)
    (hm : ∀ i ∈ s, ¬ detects S (s.erase i)) (i : ↥s) :
    ∃ x : S, ∀ j : ↥s, x.val j.val = if i = j then 1 else 0 := by
  classical
  have hn := hm i.val i.property
  unfold detects at hn
  push_neg at hn
  obtain ⟨x, hx, hz, hne⟩ := hn
  have hi : x i.val ≠ 0 := by
    intro he
    apply hne
    apply hs x hx
    intro j hj
    by_cases hji : j = i.val
    · rw [hji, he]
    · exact hz j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  refine ⟨⟨(x i.val)⁻¹ • x, S.smul_mem _ hx⟩, ?_⟩
  intro j
  change (x i.val)⁻¹ * x j.val = _
  by_cases hij : i = j
  · subst j
    simp [hi]
  · have hji : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
    rw [if_neg hij, hz j.val (Finset.mem_erase.mpr ⟨hji, j.property⟩), mul_zero]

theorem surj_coords (s : Finset A)
    (delta : ∀ i : ↥s, ∃ x : S, ∀ j : ↥s,
      x.val j.val = if i = j then 1 else 0) :
    Function.Surjective (fun x : S => fun j : ↥s => x.val j.val) := by
  choose x hx using delta
  intro y
  refine ⟨∑ i : ↥s, y i • x i, ?_⟩
  funext j
  simp [Submodule.coe_sum, Finset.sum_apply, hx, Pi.smul_apply, smul_eq_mul, mul_ite]

theorem projection_exists :
    ∃ s : Finset A, ∃ e : S ≃ₗ[L] (↥s → L), ∀ x i, e x i = x.val i.val := by
  obtain ⟨s,hs,hm⟩ := minimal_detects S
  let f : S →ₗ[L] (↥s → L) := {
    toFun := fun x j => x.val j.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hs _ (S.sub_mem x.property y.property)
    intro i hi
    exact sub_eq_zero.mpr (congrFun he ⟨i,hi⟩)
  exact ⟨s, LinearEquiv.ofBijective f ⟨inj,surj_coords S s (delta_vector S s hs hm)⟩,
    fun _ _ => rfl⟩

#print axioms projection_exists
end Q473Plus.Effect.Payload.HilbertSingle
