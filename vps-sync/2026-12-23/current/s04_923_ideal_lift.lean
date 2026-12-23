import s04_923_1_ClearIdentities

namespace Q473.CE74.ClearIdentities923
open MvPolynomial
open scoped Classical MonomialOrder

variable {R F σ : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F]

theorem ideal_lift (I : Ideal (MvPolynomial σ R)) (g : MvPolynomial σ F)
    (hg : g ∈ Ideal.map (MvPolynomial.map (algebraMap R F)) I) :
    ∃ d : R, d ≠ 0 ∧ ∃ q ∈ I,
      MvPolynomial.map (algebraMap R F) q = C (algebraMap R F d) * g := by
  change g ∈ Submodule.span (MvPolynomial σ F)
    (MvPolynomial.map (algebraMap R F) '' (I : Set (MvPolynomial σ R))) at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,hq,rfl⟩ := hx
    exact ⟨1,one_ne_zero,q,hq,by simp⟩
  | zero => exact ⟨1,one_ne_zero,0,I.zero_mem,by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨d,hd,q,hq,eq⟩ := ihx
    obtain ⟨e,he,r,hr,er⟩ := ihy
    refine ⟨d*e,mul_ne_zero hd he,C e * q + C d * r,
      I.add_mem (I.mul_mem_left _ hq) (I.mul_mem_left _ hr),?_⟩
    rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, eq, er,
      map_mul, map_mul]
    ring
  | smul a x _ ih =>
    obtain ⟨d,hd,q,hq,eq⟩ := ih
    obtain ⟨e,he,r,er⟩ := clearIdentities R (fun _ : Unit => a)
    refine ⟨e*d,mul_ne_zero he hd,r () * q,I.mul_mem_left _ hq,?_⟩
    rw [smul_eq_mul, map_mul, er (), eq, map_mul, map_mul]
    ring

theorem ideal_lift_degrees [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ R)) (G : Finset (MvPolynomial σ F))
    (hI : ∀ g ∈ G, g ∈ Ideal.map (MvPolynomial.map (algebraMap R F)) I)
    (hne : ∀ g ∈ G, g ≠ 0) :
    ∃ H : Finset (MvPolynomial σ R), (∀ q ∈ H, q ∈ I ∧ q ≠ 0) ∧
      H.image m.degree = G.image m.degree := by
  have lift (g : ↥G) : ∃ q ∈ I, q ≠ 0 ∧ m.degree q = m.degree g.val := by
    obtain ⟨d,hd,q,hq,eq⟩ := ideal_lift I g.val (hI _ g.property)
    have inj := IsFractionRing.injective R F
    have nd := (map_ne_zero_iff (algebraMap R F) inj).mpr hd
    have same (u : σ →₀ ℕ) : q.coeff u ≠ 0 ↔ g.val.coeff u ≠ 0 := by
      rw [← map_ne_zero_iff (algebraMap R F) inj, ← MvPolynomial.coeff_map, eq,
        MvPolynomial.coeff_C_mul, mul_ne_zero_iff, and_iff_right nd]
    have hg := m.coeff_degree_ne_zero_iff.mpr (hne _ g.property)
    have hqg := (same _).mpr hg
    have nq : q ≠ 0 := by
      intro h
      apply hqg
      rw [h] <;> rfl
    refine ⟨q,hq,nq,m.toSyn.injective (le_antisymm ?_ ?_)⟩
    · exact m.le_degree (mem_support_iff.mpr ((same _).mp
        (m.coeff_degree_ne_zero_iff.mpr nq)))
    · exact m.le_degree (mem_support_iff.mpr hqg)
  choose q hq hn he using lift
  refine ⟨G.attach.image q, ?_, ?_⟩
  · intro x hx
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hq g, hn g⟩
  · ext u
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨g.val,g.property,(he g).symm⟩
    · intro hu
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hu
      let z : ↥G := ⟨g,hg⟩
      exact Finset.mem_image.mpr ⟨q z,Finset.mem_image.mpr
        ⟨z,Finset.mem_attach _ _,rfl⟩,he z⟩

#print axioms ideal_lift
#print axioms ideal_lift_degrees
end Q473.CE74.ClearIdentities923
