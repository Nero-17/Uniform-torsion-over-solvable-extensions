import Mathlib
open scoped nonZeroDivisors
namespace Q473.CE74.HeightOneExtension
noncomputable section
variable {L : Type*} [Field L] (R : Subring L)

def denom (x : L) : Ideal R where
  carrier := {r | (r : L) * x ∈ R}
  zero_mem' := by simp
  add_mem' := by
    intro r s hr hs
    change ((r + s : R) : L) * x ∈ R
    rw [Subring.coe_add, add_mul]
    exact R.add_mem hr hs
  smul_mem' := by
    intro r s hs
    change ((r * s : R) : L) * x ∈ R
    rw [Subring.coe_mul, mul_assoc]
    exact R.mul_mem r.property hs

variable [IsNoetherianRing R] [IsFractionRing R L] [IsIntegrallyClosed R]

theorem height_one_extension (x : L)
    (h : ∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ r : R, r ∉ p ∧ (r : L) * x ∈ R) :
    x ∈ R := by
  by_contra hx
  let T := {y : L | y ∉ R ∧ denom R x ≤ denom R y}
  have ht : T.Nonempty := ⟨x, hx, le_rfl⟩
  let y := Function.argmaxOn (denom R) T ht
  have hy : y ∈ T := Function.argmaxOn_mem _ _ _
  let p := denom R y
  have hp : p.IsPrime := by
    constructor
    · intro he
      have h1 : (1 : R) ∈ p := he.symm ▸ (show (1 : R) ∈ (⊤ : Ideal R) from trivial)
      exact hy.1 (by simpa using (show ((1 : R) : L) * y ∈ R from h1))
    · intro a b hab
      by_cases hb : b ∈ p
      · exact Or.inr hb
      left
      have le : p ≤ denom R ((b : L) * y) := by
        intro z hz
        change (z : L) * ((b : L) * y) ∈ R
        rw [mul_left_comm]
        exact R.mul_mem b.property hz
      have hm : (b : L) * y ∈ T := ⟨hb, hy.2.trans le⟩
      have eq : p = denom R ((b : L) * y) := le.eq_of_not_lt
        (Function.not_argmaxOn_lt (denom R) T hm)
      rw [eq]
      change (a : L) * ((b : L) * y) ∈ R
      rw [← mul_assoc, ← Subring.coe_mul]
      exact hab
  obtain ⟨d, e, he⟩ := IsLocalization.exists_integer_multiple R⁰ y
  have hd : d.val ∈ p := by
    change (d.val : L) * y ∈ R
    rw [← show (e : L) = (d.val : L) * y from he]
    exact e.property
  have hne : p ≠ ⊥ := by
    intro h0
    have hd0 : d.val ∈ (⊥ : Ideal R) := h0 ▸ hd
    exact (nonZeroDivisors.ne_zero d.property) ((Ideal.mem_bot).mp hd0)
  have ex : ∃ a : R, a ∈ p ∧ ∃ b : R, (b : L) = (a : L) * y ∧ b ∉ p := by
    by_contra hn
    have stable : ∀ a : R, a ∈ p → ∀ b : R, (b : L) = (a : L) * y → b ∈ p :=
      fun a ha b hb => Classical.byContradiction fun hbp => hn ⟨a, ha, b, hb, hbp⟩
    have hi : IsAlmostIntegral R y := by
      refine ⟨d.val, d.property, ?_⟩
      intro n
      have aux : ∃ b : R, b ∈ p ∧ (b : L) = (d.val : L) * y ^ n := by
        induction n with
        | zero => exact ⟨d.val, hd, by simp⟩
        | succ n ih =>
          obtain ⟨b, hb, eb⟩ := ih
          let c : R := ⟨(b : L) * y, hb⟩
          exact ⟨c, stable b hb c rfl, by change (b : L) * y = _; rw [eb, pow_succ, mul_assoc]⟩
      obtain ⟨b, _, hb⟩ := aux
      exact ⟨b, hb⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi.isIntegral
    exact hy.1 (hz ▸ (show algebraMap R L z ∈ R from z.property))
  obtain ⟨a, ha, b, eb, hb⟩ := ex
  have hm : p ∈ (Ideal.span {a}).minimalPrimes := by
    refine ⟨⟨hp, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)⟩, ?_⟩
    intro q hq hqp z hz
    have hqa : a ∈ q := hq.2 (Ideal.subset_span (Set.mem_singleton a))
    let c : R := ⟨(z : L) * y, hz⟩
    have eq : z * b = a * c := by
      apply Subtype.ext
      change (z : L) * (b : L) = (a : L) * ((z : L) * y)
      rw [eb, mul_left_comm]
    exact (hq.1.mem_or_mem (show z * b ∈ q by rw [eq]; exact q.mul_mem_right c hqa)).resolve_right
      (fun hqb => hb (hqp hqb))
  have hle := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hm
  have heq : p.height = 1 := le_antisymm hle (by
    by_contra! hlt
    exact hne (Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp hlt)))
  obtain ⟨r, hr, hrx⟩ := h p hp heq
  exact hr (hy.2 hrx)

variable {K : Type*} [Field K] [Algebra K L] {ι : Type*}
    (A : ι → Subalgebra K L) (frame : ι → L)

/-- Rational sections regular in all of the chosen local frames. -/
def regularSections : Submodule K L where
  carrier := {x | ∀ i, frame i * x ∈ A i}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    rw [mul_add]
    exact (A i).add_mem (hx i) (hy i)
  smul_mem' := by
    intro c x hx i
    rw [mul_smul_comm]
    exact (A i).smul_mem (hx i) c

variable [∀ i, IsNoetherianRing (A i).toSubring]
    [∀ i, IsFractionRing (A i).toSubring L] [∀ i, IsIntegrallyClosed (A i).toSubring]
    {S : Type*} [AddCommGroup S] [Module K S] (generic : S →ₗ[K] L)

def extend (orders : ∀ s : S, ∀ i, ∀ p : Ideal (A i).toSubring,
    p.IsPrime → p.height = 1 → ∃ r : (A i).toSubring,
      r ∉ p ∧ (r : L) * (frame i * generic s) ∈ (A i).toSubring) :
    S →ₗ[K] regularSections A frame :=
  generic.codRestrict _ (fun s i => height_one_extension (A i).toSubring _ (orders s i))

theorem extend_injective (hg : Function.Injective generic)
    (orders : ∀ s : S, ∀ i, ∀ p : Ideal (A i).toSubring,
    p.IsPrime → p.height = 1 → ∃ r : (A i).toSubring,
      r ∉ p ∧ (r : L) * (frame i * generic s) ∈ (A i).toSubring) :
    Function.Injective (extend A frame generic orders) := by
  intro s t h
  exact hg (congrArg Subtype.val h)
end
end Q473.CE74.HeightOneExtension
