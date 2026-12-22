import TowerCad20Dominant
namespace Q473Plus.Cad
open MvPolynomial

/-- A dominant rational map is represented by homogeneous coordinates z on
the affine cover after clearing denominators. Its defining relations at the
generic point are exactly the homogeneous equations of the target. -/
theorem cad_pull_projective_form
    {k ι R S B : Type} [Field k] [CommRing R] [Nontrivial R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [Algebra k S]
    (I : Ideal (MvPolynomial ι k))
    (nd : ∃ (G : MvPolynomial ι k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ I ∧
      ∀ v : ι → k, (v ≠ 0 ∧ ∀ f ∈ I, aeval v f = 0) → aeval v G = 0)
    (z : ι → S)
    (dom : ∀ (G : MvPolynomial ι k) (e : ℕ), G.IsHomogeneous e →
      (aeval z G = 0 ↔ G ∈ I))
    (eqs : ∀ G ∈ I, aeval z G = 0)
    (b : ι) (hb : z b ≠ 0)
    (base : B → R →+* k) (Z : ℕ → Set B)
    (hz : ∀ r : R, r ≠ 0 → ∃ n, ∀ x, base x r = 0 → x ∈ Z n)
    (lift : B → Prop)
    (hl : ∀ x, lift x → ∃ y : S →ₐ[k] k,
      ∀ r, y (algebraMap R S r) = base x r) :
    ∃ n, ∀ x, lift x → x ∈ Z n := by
  obtain ⟨G,e,hdeg,hG,hv⟩ := nd
  have hn : aeval z G ≠ 0 := fun he => hG ((dom G e hdeg).mp he)
  let J := Ideal.span ({aeval z G * z b} : Set S)
  have hJ : J ≠ ⊥ := by simpa [J] using mul_ne_zero hn hb
  obtain ⟨r, hrJ, hr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.IsIntegral.under_ne_bot R hJ)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp
    (show algebraMap R S r ∈ J from hrJ)
  obtain ⟨n, hn'⟩ := hz r hr
  refine ⟨n, fun x h => hn' x ?_⟩
  obtain ⟨y,hy⟩ := hl x h
  rw [← hy r]
  rw [ha, map_mul]
  apply mul_eq_zero_of_left
  rw [map_mul]
  by_cases hyb : y (z b) = 0
  · rw [hyb, mul_zero]
  let v : ι → k := fun j => y (z j)
  have ev (P : MvPolynomial ι k) : y (aeval z P) = aeval v P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, AlgHom.commutes]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, aeval_X, hp, v]
  have hnv : v ≠ 0 := fun he => hyb (congrFun he b)
  have heq : ∀ P ∈ I, aeval v P = 0 := by
    intro P hp
    rw [← ev, eqs P hp, map_zero]
  rw [ev, hv v ⟨hnv,heq⟩, zero_mul]

end Q473Plus.Cad
