import Mathlib
namespace Q473.CE74.Support2520
open Module
variable {K L H P C U : Type*} [Field K] [Field L] [Algebra K L]
    [CommMonoid H] [Fintype C] {d m : ℕ}

structure Coordinates (H K P : Type*) [CommMonoid H] [Field K] where
  degree : H →* Multiplicative ℕ
  positive : ∃ h, 0 < (degree h).toAdd
  eval : P → H →* K
  regular : P → Subring K
  regSection : ∀ p h, eval p h ∈ regular p
  nonzero : ∀ p h, eval p h ≠ 0
  fraction : ∀ x : K, x ≠ 0 → ∃ a b : H, degree a = degree b ∧
    ∀ p, eval p a = eval p b * x

variable (D : Coordinates H K P)

theorem common_form {I : Type*} [Fintype I] (x : I → K) :
    ∃ h : H, 0 < (D.degree h).toAdd ∧
      ∀ n ≥ 1, ∀ p i, D.eval p h ^ n * x i ∈ D.regular p := by
  classical
  have single : ∀ i, ∃ h : H, ∀ p, D.eval p h * x i ∈ D.regular p := by
    intro i
    by_cases hz : x i = 0
    · exact ⟨1, fun p => by simp [hz]⟩
    obtain ⟨a,b,_,hab⟩ := D.fraction _ hz
    exact ⟨b, fun p => by rw [← hab p]; exact D.regSection p a⟩
  choose h hh using single
  obtain ⟨t,ht⟩ := D.positive
  refine ⟨t * ∏ i, h i, ?_, ?_⟩
  · rw [map_mul]
    exact Nat.add_pos_left ht (D.degree (Finset.univ.prod h)).toAdd
  intro n hn p i
  have hd : h i ∣ (t * ∏ j, h j) ^ n :=
    dvd_trans (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem h
      (Finset.mem_univ i)) t) (dvd_pow_self _ (by omega))
  obtain ⟨z,hz⟩ := hd
  rw [← map_pow, hz, map_mul, mul_comm (D.eval p (h i)), mul_assoc]
  exact (D.regular p).mul_mem (D.regSection p z) (hh i p)

theorem both (b : Basis (Fin d) K L) (gen : C → Fin m → L)
    (span : ∀ c (y : L), ∃ a : Fin m → K, y = ∑ j, a j • gen c j)
    (chart : P → C) (points : U → Set P)
    (lower upper : H → ℕ → U → Set K) (target : U → Set L)
    (neg : ∀ h n u x, x ∈ lower h n u ↔ ∀ p ∈ points u,
      ∃ r ∈ D.regular p, x = r * D.eval p h ^ n)
    (pos : ∀ h n u x, x ∈ upper h n u ↔ ∀ p ∈ points u,
      D.eval p h ^ n * x ∈ D.regular p)
    (sections : ∀ u y, y ∈ target u ↔ ∀ p ∈ points u,
      ∃ a : Fin m → K, (∀ j, a j ∈ D.regular p) ∧
        y = ∑ j, a j • gen (chart p) j) :
    ∃ h : H, 0 < (D.degree h).toAdd ∧ ∀ n ≥ 1, ∀ u : U, ∀ i : Fin d,
      (∀ x ∈ lower h n u, x • b i ∈ target u) ∧
      (∀ y ∈ target u, b.equivFun y i ∈ upper h n u) := by
  classical
  choose a ha using span
  let coeff : Bool × C × Fin d × Fin m → K :=
    fun z => if z.1 then a z.2.1 (b z.2.2.1) z.2.2.2
      else b.equivFun (gen z.2.1 z.2.2.2) z.2.2.1
  obtain ⟨h,hd,hreg⟩ := common_form D coeff
  refine ⟨h, hd, ?_⟩
  intro n hn u i
  constructor
  · intro x hx
    apply (sections _ _).mpr
    intro p hp
    obtain ⟨r,hr,he⟩ := (neg _ _ _ _).mp hx p hp
    refine ⟨fun j => x * a (chart p) (b i) j, ?_, ?_⟩
    · intro j
      simp only [he, mul_assoc]
      exact (D.regular p).mul_mem hr (hreg n hn p (true,chart p,i,j))
    · calc
        _ = x • (∑ j, a (chart p) (b i) j • gen (chart p) j) :=
          congrArg (fun y : L => x • y) (ha (chart p) (b i))
        _ = _ := by simp only [Finset.smul_sum, mul_smul]
  · intro y hy
    apply (pos _ _ _ _).mpr
    intro p hp
    obtain ⟨r,hr,he⟩ := (sections _ _).mp hy p hp
    rw [he, map_sum, Finset.sum_apply, Finset.mul_sum]
    apply (D.regular p).sum_mem
    intro j _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact (D.regular p).mul_mem (hr j) (hreg n hn p (false,chart p,i,j))

end Q473.CE74.Support2520
