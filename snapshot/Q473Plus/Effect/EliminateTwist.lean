import Q473Plus.Effect.RationalCut
namespace Q473Plus.Effect
open scoped Pointwise
open Filter
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l a b : ℕ}
    (H : Fin l → S × (∀ j, A j))

def eliminateTwist [Encodable J] [Fintype J] [DecidableEq J] [DecidableEq S]
    (j₀ : J) (q : Fin l) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (hn : (H q).1 ≠ 0)
    (enum : ∀ j, ℕ → A j) (onto : ∀ j, Function.Surjective (enum j))
    (units : ∀ᶠ b : ℕ in Filter.atTop, ∀ j, ∃ v ∈ tupleSpace A h t (b,-1), IsUnit (v.2 j))
    (w : S × (∀ j, A j)) (nz : w.1 ≠ 0)
    (all : ∀ j, ∀ v : A j →ₐ[K] K, v (w.2 j) = 0)
    (grade : ℤ × ℤ) (hg : w ∈ tupleSpace A h t grade) (pos : 0 ≤ grade.2) :
    Σ m : ℕ, {s : S × (∀ j, A j) // s ∈ tupleSpace A h t (m,0) ∧ s.1 ≠ 0 ∧
      ∀ j, ∀ v : A j →ₐ[K] K, v (s.2 j) = 0} := by
  let r := twistScan A h t enum j₀ onto units
  let u := (r.2.val j₀).val
  have hu : u ∈ tupleSpace A h t (r.1,-1) := (r.2.val j₀).property
  have un : u.1 ≠ 0 := by
    intro bad
    have e : u = 0 := tuple_injective A h t _ hu (Submodule.zero_mem _) bad
    have unit : IsUnit (u.2 j₀) := r.2.property j₀
    rw [e] at unit
    exact unit.ne_zero rfl
  let k := (-grade.1).toNat
  let n := grade.2.toNat
  let m := grade.1.toNat + n * r.1
  refine ⟨m,w * (H q ^ k * u ^ n),?_,mul_ne_zero nz
    (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ un)),?_⟩
  · have hp := section_product _ (tuple_one A h t) (tuple_mul A h t)
      (Finset.univ : Finset (Fin k)) (fun _ => H q) (1,0) (fun _ => hh q)
    have up := section_product _ (tuple_one A h t) (tuple_mul A h t)
      (Finset.univ : Finset (Fin n)) (fun _ => u) (r.1,-1) (fun _ => hu)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp up
    have e := tuple_mul A h t _ _ (Submodule.mul_mem_mul hg
      (tuple_mul A h t _ _ (Submodule.mul_mem_mul hp up)))
    rw [show grade + (k • ((1:ℤ),(0:ℤ)) + n • ((r.1:ℤ),(-1:ℤ))) = ((m:ℤ),0) by
      ext <;> simp [m,k,n] <;> omega] at e
    exact e
  intro j v
  change v (w.2 j * _) = 0
  rw [map_mul,all,zero_mul]
end Q473Plus.Effect
