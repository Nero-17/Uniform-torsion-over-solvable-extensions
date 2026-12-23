import Mathlib
namespace Q473.CE74.Twist879
open Set
noncomputable section
variable {I F : Type*} [Fintype I] [Field F] {J : I → Type*} [∀ i, Fintype (J i)]

-- Fractional sections are embedded in the common generic fibre.
structure Charts (I F : Type*) [Field F] (J : I → Type*) where
  ring : I → Subring F
  coordinate : I → Fˣ
  ratio : ∀ i j, (coordinate i : F) / coordinate j ∈ ring j
  antiCanonical : ∀ i, Submodule (ring i) F
  generators : ∀ i, J i → F
  span : ∀ i, Submodule.span (ring i) (Set.range (generators i)) = antiCanonical i
  overlap : ∀ i j k, ∃ (m : antiCanonical j) (d : Submonoid.powers
      (⟨(coordinate i : F) / coordinate j, ratio i j⟩ : ring j)),
      generators i k = (m.val : F) / (d.val.val : F)

variable (C : Charts I F J)

def localValue (b : ℕ) (s : F) (j : I) : F := s / (C.coordinate j : F) ^ b

def sections (b : ℕ) : Set F := {s | ∀ j, localValue C b s j ∈ C.antiCanonical j}

def extend (b : ℕ) (p : Σ i, J i) : F := (C.coordinate p.1 : F) ^ b * C.generators p.1 p.2

theorem localFormula (b : ℕ) (p : Σ i, J i) (j : I) :
    localValue C b (extend C b p) j =
      ((C.coordinate p.1 : F) / C.coordinate j) ^ b * C.generators p.1 p.2 := by
  rw [localValue,extend,div_pow,div_mul_eq_mul_div]

theorem clear (p : Σ i, J i) (j : I) : ∃ n : ℕ, ∀ b ≥ n,
    localValue C b (extend C b p) j ∈ C.antiCanonical j := by
  obtain ⟨m,d,hd⟩ := C.overlap p.1 j p.2
  obtain ⟨n,hn⟩ := d.property
  let r : C.ring j := ⟨(C.coordinate p.1 : F) / C.coordinate j,C.ratio p.1 j⟩
  have nz : (r : F) ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hdv : (d.val.val : F) = (r : F) ^ n := by
    change r ^ n = d.val at hn
    rw [← hn,Subring.coe_pow]
  refine ⟨n,fun b hb => ?_⟩
  rw [localFormula,hd,hdv]
  change (r : F) ^ b * (m.val / (r : F) ^ n) ∈ C.antiCanonical j
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
  have h := (C.antiCanonical j).smul_mem (r ^ a) m.property
  change ((r ^ a : C.ring j) : F) * m.val ∈ C.antiCanonical j at h
  rw [Subring.coe_pow] at h
  rw [pow_add, mul_comm ((r : F) ^ n), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n nz)]
  exact h

theorem transition (s : F) (b : ℕ) (i j : I) :
    localValue C b s j = ((C.coordinate i : F) / C.coordinate j) ^ b * localValue C b s i := by
  unfold localValue
  rw [div_pow]
  field_simp

theorem twist_generators : ∃ b : ℕ, 1 ≤ b ∧
    (∀ p, extend C b p ∈ sections C b) ∧
    (∀ j, Submodule.span (C.ring j) (Set.range (fun p => localValue C b (extend C b p) j)) =
      C.antiCanonical j) := by
  classical
  choose n hn using clear C
  let b := 1 + Finset.univ.sup (fun q : (Σ i, J i) × I => n q.1 q.2)
  have he : ∀ p, extend C b p ∈ sections C b := by
    intro p j
    exact hn p j b ((Finset.le_sup (f := fun q : (Σ i, J i) × I => n q.1 q.2)
      (Finset.mem_univ (p,j))).trans (Nat.le_add_left _ _))
  refine ⟨b,Nat.le_add_right _ _,he,fun j => le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact he p j
  · rw [← C.span j]
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨j,k⟩,by simp [localFormula]⟩

theorem enumerate {W : Type*} [Encodable W] (test : W → Prop) [DecidablePred test]
    (existsGood : ∃ w, test w) : ∃ n : ℕ, ∃ w, (Encodable.decode n : Option W) = some w ∧ test w := by
  obtain ⟨w,hw⟩ := existsGood
  exact ⟨Encodable.encode w,w,Encodable.encodek w,hw⟩

end
end Q473.CE74.Twist879
