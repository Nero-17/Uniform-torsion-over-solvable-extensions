import Q473Plus.Effect.SpreadNoSolution
namespace Q473Plus.Effect
open MvPolynomial
variable {A σ : Type} [CommRing A] {n : ℕ}
def scalarTest {R : Type} [CommRing R] [DecidableEq A] [DecidableEq R]
    (c : A → R) (base : ℕ → A) (poly : ℕ → R) (w : Fin n → R)
    (i : ℕ) : Bool :=
  let u := (Encodable.decode (α := ℕ × (Fin n → ℕ)) i).getD (0,0)
  decide (base u.1 ≠ 0 ∧ (∑ j, poly (u.2 j) * w j) = c (base u.1))

theorem scalarTest_spec [DecidableEq A] [DecidableEq (MvPolynomial σ A)]
    (base : ℕ → A) (poly : ℕ → MvPolynomial σ A)
    (hb : Function.Surjective base) (hp : Function.Surjective poly)
    (w : Fin n → MvPolynomial σ A) :
    (∃ i, scalarTest C base poly w i = true) ↔
      ∃ a : A, a ≠ 0 ∧ C a ∈ Ideal.span (Set.range w) := by
  simp only [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨i,hi⟩
    simp only [scalarTest,decide_eq_true_eq] at hi
    exact ⟨_,hi.1,_,hi.2⟩
  · rintro ⟨a,ha,c,hc⟩
    obtain ⟨b,rfl⟩ := hb a
    choose u hu using fun i => hp (c i)
    refine ⟨Encodable.encode (b,u),?_⟩
    simp only [scalarTest,Encodable.encodek,Option.getD_some,decide_eq_true_eq,hu]
    exact ⟨ha,hc⟩

theorem scalarTest_complete [IsDomain A] [Finite σ] [DecidableEq A] [DecidableEq (MvPolynomial σ A)]
    (K Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (base : ℕ → A) (poly : ℕ → MvPolynomial σ A)
    (hb : Function.Surjective base) (hp : Function.Surjective poly)
    (w : Fin n → MvPolynomial σ A) :
    (∃ i, scalarTest C base poly w i = true) ↔
    ¬ ∃ x : σ → Ω, ∀ i, aeval x ((w i).map (algebraMap A K)) = 0 := by
  rw [scalarTest_spec base poly hb hp]
  refine ⟨?_,spread_no_solution K Ω w⟩
  rintro ⟨a,ha,mem⟩
  exact excludes_zeros mem _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)
#print axioms scalarTest_complete
def scalarSearch (test : ℕ → Bool) (h : ∃ i, test i = true)
    (i : ℕ) (hi : i ≤ Nat.find h) : {j : ℕ // test j = true} :=
  if e : test i = true then ⟨i,e⟩
  else scalarSearch test h (i+1) (by
    have ne : i ≠ Nat.find h := by rintro rfl; exact e (Nat.find_spec h)
    omega)
termination_by Nat.find h - i
decreasing_by
  have ne : i ≠ Nat.find h := by rintro rfl; exact e (Nat.find_spec h)
  omega

def findScalar {R : Type} [CommRing R] [DecidableEq A] [DecidableEq R]
    (c : A → R) (base : ℕ → A) (poly : ℕ → R) (w : Fin n → R)
    (h : ∃ i, scalarTest c base poly w i = true) : A :=
  let i := (scalarSearch _ h 0 (Nat.zero_le _)).val
  base ((Encodable.decode (α := ℕ × (Fin n → ℕ)) i).getD (0,0)).1

theorem findScalar_spec [DecidableEq A] [DecidableEq (MvPolynomial σ A)]
    (base : ℕ → A) (poly : ℕ → MvPolynomial σ A) (w : Fin n → MvPolynomial σ A)
    (h : ∃ i, scalarTest C base poly w i = true) :
    let a := findScalar C base poly w h
    a ≠ 0 ∧ C a ∈ Ideal.span (Set.range w) := by
  have good := (scalarSearch _ h 0 (Nat.zero_le _)).property
  simp only [scalarTest,decide_eq_true_eq] at good
  exact ⟨good.1,Ideal.mem_span_range_iff_exists_fun.mpr ⟨_,good.2⟩⟩
#print axioms findScalar_spec
theorem findScalar_avoids [IsDomain A] [Finite σ] [DecidableEq A] [DecidableEq (MvPolynomial σ A)]
    (K Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (base : ℕ → A) (poly : ℕ → MvPolynomial σ A)
    (hb : Function.Surjective base) (hp : Function.Surjective poly)
    (w : Fin n → MvPolynomial σ A)
    (no : ¬ ∃ x : σ → Ω, ∀ i, aeval x ((w i).map (algebraMap A K)) = 0) :
    let h := (scalarTest_complete K Ω base poly hb hp w).mpr no
    let a := findScalar C base poly w h
    a ≠ 0 ∧ ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (f : A →+* k),
      f a ≠ 0 → ¬ ∃ x : σ → L, ∀ i, aeval x ((w i).map f) = 0 := by
  intro h a
  obtain ⟨ha,hm⟩ := findScalar_spec base poly w h
  exact ⟨ha,fun _ _ _ _ _ f hf => excludes_zeros hm f hf⟩
#print axioms findScalar_avoids
end Q473Plus.Effect
