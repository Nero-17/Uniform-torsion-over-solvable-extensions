import Mathlib

noncomputable section
namespace Q473.Residue584

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

abbrev Lat (p d : ℕ) [Fact p.Prime] := Fin d → ℤ_[p]
abbrev Red (p d : ℕ) := Fin d → ZMod p

def reduce (x : Lat p d) : Red p d := fun i => PadicInt.toZMod (x i)

theorem lift_vector (y : Red p d) : ∃ x : Lat p d, reduce x = y := by
  refine ⟨fun i => ((y i).val : ℤ_[p]), ?_⟩
  funext i
  simp [reduce]

def reduced (L : Submodule ℤ_[p] (Lat p d)) : Submodule (ZMod p) (Red p d) where
  carrier := reduce '' (L : Set (Lat p d))
  zero_mem' := ⟨0, L.zero_mem, by funext i; simp [reduce]⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, L.add_mem hx hy, by funext i; simp [reduce]⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, rfl⟩
    refine ⟨(r.val : ℤ_[p]) • x, L.smul_mem _ hx, ?_⟩
    funext i
    simp [reduce, smul_eq_mul]

/-- Numerator coordinates: a represents the form with coefficients aᵢ/p. -/
def value (a x : Lat p d) : ℚ_[p] :=
  algebraMap ℤ_[p] ℚ_[p] (∑ i, a i * x i) / (p : ℚ_[p])

def integralOn (L : Submodule ℤ_[p] (Lat p d)) : Set (Lat p d) :=
  {a | ∀ x ∈ L, ∃ t : ℤ_[p], value a x = algebraMap ℤ_[p] ℚ_[p] t}

def pairing : Lat p d →+ Module.Dual (ZMod p) (Red p d) where
  toFun a :=
    { toFun := fun y => ∑ i, y i * reduce a i
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c y; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  map_zero' := by
    apply LinearMap.ext
    intro y
    change (∑ i, y i * reduce (0 : Lat p d) i) = 0
    simp [reduce]
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro y
    change (∑ i, y i * reduce (a+b) i) =
      (∑ i, y i * reduce a i) + ∑ i, y i * reduce b i
    simp [reduce, mul_add, Finset.sum_add_distrib]

theorem eval (a x : Lat p d) :
    pairing a (reduce x) = PadicInt.toZMod (∑ i, a i * x i) := by
  change (∑ i, reduce x i * reduce a i) = _
  simp [reduce, map_sum, mul_comm]

theorem integral_iff (a x : Lat p d) :
    (∃ t : ℤ_[p], value a x = algebraMap ℤ_[p] ℚ_[p] t) ↔
      pairing a (reduce x) = 0 := by
  rw [eval, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have hn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  unfold value
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, IsFractionRing.injective ℤ_[p] ℚ_[p] ?_⟩
    rw [map_mul, map_natCast, mul_comm]
    exact (div_eq_iff hn).mp ht
  · rintro ⟨t, ht⟩
    refine ⟨t, (div_eq_iff hn).mpr ?_⟩
    rw [ht, map_mul, map_natCast, mul_comm]

theorem onto : Function.Surjective (pairing (p := p) (d := d)) := by
  intro f
  obtain ⟨a, ha⟩ := lift_vector (p := p) (d := d) (fun i => f (Pi.single i 1))
  refine ⟨a, LinearMap.ext fun y => ?_⟩
  change (∑ i, y i * reduce a i) = f y
  have decomp : (∑ i, y i • (Pi.single i 1 : Red p d)) = y := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ha]
  calc
    _ = f (∑ i, y i • (Pi.single i 1 : Red p d)) := by
      simp [map_sum, smul_eq_mul]
    _ = f y := congrArg f decomp

theorem kernel (a : Lat p d) :
    pairing a = 0 ↔ a ∈ integralOn ⊤ := by
  constructor
  · intro h x _
    exact (integral_iff a x).mpr (by simp [h])
  · intro h
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := lift_vector y
    exact (integral_iff a x).mp (h x Submodule.mem_top)

theorem image (L : Submodule ℤ_[p] (Lat p d)) :
    pairing '' integralOn L = ((reduced L).dualAnnihilator :
      Set (Module.Dual (ZMod p) (Red p d))) := by
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨x, hx, rfl⟩
    exact (integral_iff a x).mp (ha x hx)
  · intro hf
    obtain ⟨a, rfl⟩ := onto f
    refine ⟨a, ?_, rfl⟩
    intro x hx
    exact (integral_iff a x).mpr ((Submodule.mem_dualAnnihilator _).mp hf
      (reduce x) ⟨x, hx, rfl⟩)

/-- No integral form on L is lost by restricting to numerator coordinates:
evaluate the form on each p times a basis vector. -/
theorem covers (L : Submodule ℤ_[p] (Lat p d))
    (lo : ∀ x : Lat p d, (p : ℤ_[p]) • x ∈ L)
    (c : Fin d → ℚ_[p])
    (hc : ∀ x ∈ L, ∃ t : ℤ_[p],
      (∑ i, c i * algebraMap ℤ_[p] ℚ_[p] (x i)) = algebraMap ℤ_[p] ℚ_[p] t) :
    ∃ a ∈ integralOn L, ∀ x : Lat p d,
      value a x = ∑ i, c i * algebraMap ℤ_[p] ℚ_[p] (x i) := by
  have lift (i : Fin d) : ∃ t : ℤ_[p],
      c i * (p : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] t := by
    obtain ⟨t, ht⟩ := hc _ (lo (Pi.single i 1))
    refine ⟨t, ?_⟩
    rw [Finset.sum_eq_single i] at ht
    · simpa [Pi.single_apply, smul_eq_mul] using ht
    · intro j _ hji
      simp [Pi.single_apply, hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  choose a ha using lift
  have eq (x : Lat p d) :
      value a x = ∑ i, c i * algebraMap ℤ_[p] ℚ_[p] (x i) := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)).mpr
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, ← ha i]
    ring
  refine ⟨a, ?_, eq⟩
  intro x hx
  rw [eq]
  exact hc x hx

end Q473.Residue584
