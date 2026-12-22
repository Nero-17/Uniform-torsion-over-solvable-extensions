import Mathlib

namespace Q473Plus.Effect.Atlas.Query

variable {A : Type*} [CommRing A] {ι : Type*}
    (s : ι → A) (cover : Ideal.span (Set.range s) = ⊤)
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    [∀ i, IsLocalization.Away (s i) (B i)]

include cover

theorem divisor_local_le (J K : Ideal A)
    (h : ∀ i, J.map (algebraMap A (B i)) ≤ K.map (algebraMap A (B i))) :
    J ≤ K := by
  intro x hx
  let L : Ideal A := {
    carrier := {a | a * x ∈ K}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change (a + b) * x ∈ K
      rw [add_mul]
      exact K.add_mem ha hb
    smul_mem' := by
      intro a b hb
      change (a * b) * x ∈ K
      rw [mul_assoc]
      exact K.mul_mem_left a hb }
  have le : Ideal.span (Set.range s) ≤ L.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi := h i (Ideal.mem_map_of_mem (algebraMap A (B i)) hx)
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (s i)) (B i)] at hi
    obtain ⟨d, hd, hm⟩ := hi
    obtain ⟨n, rfl⟩ := hd
    exact ⟨n, hm⟩
  rw [cover] at le
  have one : (1 : A) ∈ L.radical := le (by simp)
  obtain ⟨n, hn⟩ := one
  change (1 : A) ^ n * x ∈ K at hn
  simpa using hn

theorem divisor_local_eq (J K : Ideal A) :
    J = K ↔ ∀ i, J.map (algebraMap A (B i)) = K.map (algebraMap A (B i)) := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    exact le_antisymm (divisor_local_le s cover B J K fun i => (h i).le)
      (divisor_local_le s cover B K J fun i => (h i).ge)

theorem divisor_local_power (J : Ideal A) (a : A) (q : ℕ) :
    J ^ q = Ideal.span {a} ↔ ∀ i,
      (J.map (algebraMap A (B i))) ^ q = Ideal.span {algebraMap A (B i) a} := by
  rw [divisor_local_eq s cover B]
  simp only [Ideal.map_pow, Ideal.map_span, Set.image_singleton]

theorem divisor_common_refinement {T : ι → Type*} [∀ i, CommRing (T i)]
    (φ : ∀ i, T i →+* B i) (K : ∀ i, Ideal (T i)) (b : ∀ i, T i)
    (J : Ideal A) (a : A) (q : ℕ)
    (source : ∀ i, K i ^ q = Ideal.span {b i})
    (ideal : ∀ i, (K i).map (φ i) = J.map (algebraMap A (B i)))
    (section_eq : ∀ i, Ideal.span {φ i (b i)} = Ideal.span {algebraMap A (B i) a}) :
    J ^ q = Ideal.span {a} := by
  apply (divisor_local_power s cover B J a q).mpr
  intro i
  rw [← ideal i, ← Ideal.map_pow, source i, Ideal.map_span, Set.image_singleton]
  exact section_eq i

end Q473Plus.Effect.Atlas.Query

