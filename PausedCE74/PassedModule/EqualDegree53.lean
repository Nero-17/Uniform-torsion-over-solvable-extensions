import SingleDegree13

open MvPolynomial
namespace Cartier473

variable {k ι : Type*} [CommRing k] [DecidableEq ι]

theorem equalDegreeChart53 (i : ι) (D : ℕ) (I J : Ideal (MvPolynomial ι k))
    (g h : Set (MvPolynomial ι k)) (gi : Ideal.span g = I) (hj : Ideal.span h = J)
    (dg : ∀ a ∈ g, ∃ d ≤ D, a.IsHomogeneous d)
    (dh : ∀ a ∈ h, ∃ d ≤ D, a.IsHomogeneous d)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D → (a ∈ I ↔ a ∈ J)) :
    Ideal.map (dehom11 k i) I = Ideal.map (dehom11 k i) J := by
  exact le_antisymm
    (pureChartLe13 i I J g gi
      (singleDegreeTest13 i D I J g gi dg (fun a ha => (test a ha).mp)))
    (pureChartLe13 i J I h hj
      (singleDegreeTest13 i D J I h hj dh (fun a ha => (test a ha).mpr)))

theorem equalDegreeSection53 {A : Type*} [CommRing A] (i : ι)
    (q : MvPolynomial {r : ι // r ≠ i} k →+* A)
    (D : ℕ) (I J : Ideal (MvPolynomial ι k))
    (g h : Set (MvPolynomial ι k)) (gi : Ideal.span g = I) (hj : Ideal.span h = J)
    (dg : ∀ a ∈ g, ∃ d ≤ D, a.IsHomogeneous d)
    (dh : ∀ a ∈ h, ∃ d ≤ D, a.IsHomogeneous d)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D → (a ∈ I ↔ a ∈ J)) :
    Ideal.map q (Ideal.map (dehom11 k i) I) =
      Ideal.map q (Ideal.map (dehom11 k i) J) :=
  congrArg (Ideal.map q) (equalDegreeChart53 i D I J g h gi hj dg dh test)

end Cartier473
