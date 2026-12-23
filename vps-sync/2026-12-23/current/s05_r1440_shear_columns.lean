import s05_primitive_quot_basis
import s05_r1440_primitive_reduce
import s05_r1440_sat_double

noncomputable section
namespace Q473.CE74.ShearColumns1440
open SatReduce

variable {E : Type*} [Ring E]

def Z (z w : E) : (E × E) →ₗ[ℤ] (E × E) where
  toFun x := (z * x.2, -w * x.1)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by
    apply Prod.ext
    · change z * (c • x.2) = c • (z * x.2)
      rw [mul_smul_comm]
    · change (-w) * (c • x.1) = c • ((-w) * x.1)
      rw [mul_smul_comm]

def Columns (O : Submodule ℤ E) (i : ℕ) (z w : E) : Prop :=
  ∀ (p : ℕ) (_ : p.Prime) (b : Module.Basis (Fin (2 * i)) (ZMod p)
    ((O ⧸ multiples O p) × (O ⧸ multiples O p))),
    let v : Fin (2 * i + 1) → ((E ⧸ multiples E p) × (E ⧸ multiples E p)) :=
      Fin.cons ((multiples E p).mkQ z, 0) (fun j => reduceDouble p O (b j))
    LinearIndependent (ZMod p) v ∧ ∀ j, ∃ x y : O × O,
      let u : E × E := ((y.1 : E), (y.2 : E)) - Z z w ((x.1 : E), (x.2 : E))
      ((multiples E p).mkQ u.1, (multiples E p).mkQ u.2) = v j

theorem columns (O : Submodule ℤ E) (one : (1 : E) ∈ O)
    (sat : ∀ (n : ℤ), n ≠ 0 → ∀ x : E, n • x ∈ O → x ∈ O)
    {n : ℕ} (B : Module.Basis (Fin n) ℤ (E ⧸ O)) (k : Fin n)
    (z : E) (hz : O.mkQ z = B k) (w : E) (i : ℕ) : Columns O i z w := by
  intro p hp b
  dsimp only
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hi, hw⟩ := sat_double p O hp sat b (Z z w)
  obtain ⟨F, _, kill, nz⟩ := Primitive1440.primitive_reduce p hp O B k z hz
  have bridge : Primitive1440.multiples p E = multiples E p := by
    apply Submodule.ext
    intro x
    rfl
  have outside : ((multiples E p).mkQ z, (0 : E ⧸ multiples E p)) ∉
      LinearMap.range (reduceDouble p O) := by
    rintro ⟨a, ha⟩
    have h : reduce p O a.1 = (multiples E p).mkQ z := congrArg Prod.fst ha
    obtain ⟨x, hx⟩ := (multiples O p).mkQ_surjective a.1
    rw [← hx, reduce_mk, ← bridge] at h
    exact nz ((congrArg F h.symm).trans (kill x x.property))
  constructor
  · apply hi.finCons
    intro h
    apply outside
    refine (Submodule.span_le.mpr ?_ : Submodule.span (ZMod p)
      (Set.range (fun j => reduceDouble p O (b j))) ≤ LinearMap.range (reduceDouble p O)) h
    rintro _ ⟨j, rfl⟩
    exact ⟨b j, rfl⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      refine ⟨(0, ⟨-1, O.neg_mem one⟩), 0, ?_⟩
      simp [Z]
    | succ j => simpa only [Fin.cons_succ] using hw j

theorem common_lift [Module.Finite ℤ E] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ι : E →ₗ[ℤ] V) (S : Submodule ℚ V)
    (proper : (S.restrictScalars ℤ).comap ι ≠ ⊤)
    (one : (1 : E) ∈ (S.restrictScalars ℤ).comap ι)
    (sat : ∀ (m : ℤ), m ≠ 0 → ∀ x : E, m • x ∈ (S.restrictScalars ℤ).comap ι →
      x ∈ (S.restrictScalars ℤ).comap ι) (i : ℕ) :
    let O := (S.restrictScalars ℤ).comap ι
    ∃ (n : ℕ) (B : Module.Basis (Fin n) ℤ (E ⧸ O)) (k : Fin n),
      (∃ z : E, O.mkQ z = B k ∧ ∀ w, Columns O i z w) ∧
      ∀ z : E, O.mkQ z = B k → ∀ w, Columns O i z w := by
  let O := (S.restrictScalars ℤ).comap ι
  obtain ⟨n, ⟨B⟩⟩ := Primitive1349.quotient_basis ι S
  have hn : Nonempty (Fin n) := by
    by_contra h
    apply proper
    apply top_unique
    intro x _
    apply (Submodule.Quotient.mk_eq_zero O).mp
    apply B.repr.injective
    apply Finsupp.ext
    intro j
    exact (h ⟨j⟩).elim
  obtain ⟨k⟩ := hn
  obtain ⟨z, hz⟩ := O.mkQ_surjective (B k)
  exact ⟨n, B, k, ⟨z, hz, fun w => columns O one sat B k z hz w i⟩,
    fun u hu w => columns O one sat B k u hu w i⟩

end Q473.CE74.ShearColumns1440
