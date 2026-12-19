import Q473Plus.Lie.Nested
namespace Q473Plus.Exact
open Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]

theorem low_two_dvd : (2 : ℤ_[p]) ∣ (p : ℤ_[p])^12 := by
  have h : ((2 : ℕ) : ℤ_[p]) ≠ 0 := by norm_num
  have val : ((2 : ℕ) : ℤ_[p]).valuation = multiplicity p 2 := by
    rw [PadicInt.valuation,PadicInt.coe_natCast,Padic.valuation_natCast,Int.toNat_natCast]
  have le : ((2 : ℕ) : ℤ_[p]).valuation ≤ 12 := by
    rw [val]
    have hl : multiplicity p 2 ≤ Nat.log p 2 := multiplicity_le_nat_log 2
    have hn := Nat.log_lt_self p (show (2 : ℕ) ≠ 0 by decide)
    omega
  have div : ((2 : ℕ) : ℤ_[p]) ∣ (p : ℤ_[p])^12 := by
    rw [PadicInt.unitCoeff_spec h]
    obtain ⟨b,hb⟩ := pow_dvd_pow (p : ℤ_[p]) le
    refine ⟨↑(PadicInt.unitCoeff h)⁻¹ * b,?_⟩
    rw [hb,mul_mul_mul_comm,Units.mul_inv,one_mul]
  simpa using div

theorem low_disk (P : Submodule ℤ_[p] A) {x y : A} (hx : x ∈ P) (hy : y ∈ P)
    (h : x*y-y*x ∈ scaled (p : ℤ_[p]) 12 P) :
    ∃ f g : ℕ → A, (∀ n, f n ∈ P) ∧ (∀ n, g n ∈ P) ∧ ∀ t : ℚ_[p],
      HasSum (fun n => t^n • f n) (t • x + t • y + (2 : ℚ_[p])⁻¹ •
        ((t • x)*(t • y)-(t • y)*(t • x))) ∧
      HasSum (fun n => t^n • g n) ((t • x)*(t • y)-(t • y)*(t • x)) := by
  obtain ⟨z,hz,he⟩ := h
  change (p : ℤ_[p])^12 • z = x*y-y*x at he
  have hb : x*y-y*x ∈ P := he ▸ P.smul_mem _ hz
  have half : (2 : ℚ_[p])⁻¹ • (x*y-y*x) ∈ P := by
    obtain ⟨c,hc⟩ := low_two_dvd (p := p)
    rw [← he,hc,mul_smul,← IsScalarTower.algebraMap_smul ℚ_[p] (2 : ℤ_[p]),
      map_ofNat, inv_smul_smul₀ (by norm_num : (2 : ℚ_[p]) ≠ 0)]
    exact P.smul_mem _ hz
  let mono := fun (k : ℕ) (a : A) (n : ℕ) => if n = k then a else 0
  have mem (k : ℕ) (a : A) (ha : a ∈ P) (n : ℕ) : mono k a n ∈ P := by
    unfold mono
    split
    · exact ha
    · exact P.zero_mem
  have hs (t : ℚ_[p]) (k : ℕ) (a : A) : HasSum (fun n => t^n • mono k a n) (t^k • a) := by
    have eq : (fun n => t^n • mono k a n) = (fun n => if n = k then t^k • a else 0) := by
      funext n
      by_cases hn : n = k <;> simp [mono,hn]
    rw [eq]
    exact hasSum_ite_eq k _
  refine ⟨fun n => mono 1 (x+y) n + mono 2 ((2 : ℚ_[p])⁻¹ • (x*y-y*x)) n,
    mono 2 (x*y-y*x),fun n => P.add_mem (mem _ _ (P.add_mem hx hy) n) (mem _ _ half n),
    mem _ _ hb,?_⟩
  intro t
  have eq : (t • x)*(t • y)-(t • y)*(t • x) = t^2 • (x*y-y*x) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,pow_two,
      mul_smul,smul_sub,smul_sub]
  rw [eq]
  refine ⟨?_,hs t 2 _⟩
  simpa only [pow_one,smul_add,smul_comm (2 : ℚ_[p])⁻¹ (t^2)] using
    (hs t 1 (x+y)).add (hs t 2 ((2 : ℚ_[p])⁻¹ • (x*y-y*x)))
end Q473Plus.Exact

