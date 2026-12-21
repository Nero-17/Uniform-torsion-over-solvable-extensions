import MinorFraction
import MinorIdentity

namespace Q473Plus.Lie.Grid

theorem minorSplit04 {R K α β γ : Type} [CommRing R] [Field K]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (φ : R →+* K) (p : R) (hp : φ p ≠ 0) (N s : ℕ) (hs : 2*s ≤ N)
    (A B : Matrix β α R) (C D : Matrix γ β R)
    (P : Matrix α β R) (Q : Matrix β γ R)
    (I : Ideal R) (hI : I = Ideal.span ({p^N} : Set R))
    (hA : ∀ i j, Ideal.Quotient.mk I (A i j) = Ideal.Quotient.mk I (B i j))
    (hC : ∀ i j, Ideal.Quotient.mk I (C i j) = Ideal.Quotient.mk I (D i j))
    (a b : Matrix β α K) (c d : Matrix γ β K)
    (u : Matrix α β K) (v : Matrix β γ K)
    (ea : ∀ i j, φ (A i j) = φ p ^ s * a i j)
    (eb : ∀ i j, φ (B i j) = φ p ^ s * b i j)
    (ec : ∀ i j, φ (C i j) = φ p ^ s * c i j)
    (ed : ∀ i j, φ (D i j) = φ p ^ s * d i j)
    (eu : ∀ i j, φ (P i j) = φ p ^ s * u i j)
    (ev : ∀ i j, φ (Q i j) = φ p ^ s * v i j)
    (split : b * u + v * d = (1 : Matrix β β K)) :
    ∀ i j, ∃ z : R, (a * u + v * c - (1 : Matrix β β K) : Matrix β β K) i j = φ p ^ (N - 2*s) * φ z := by
  subst I
  let num := fun (X : Matrix β α R) (Y : Matrix γ β R) (k : β × β) =>
    (X * P + Q * Y : Matrix β β R) k.1 k.2 - p^(2*s) * (1 : Matrix β β R) k.1 k.2
  let val := fun (X : Matrix β α K) (Y : Matrix γ β K) (k : β × β) =>
    (X * u + v * Y - (1 : Matrix β β K) : Matrix β β K) k.1 k.2
  have clear (X : Matrix β α R) (Y : Matrix γ β R)
      (x : Matrix β α K) (y : Matrix γ β K)
      (ex : ∀ i j, φ (X i j) = φ p ^ s * x i j)
      (ey : ∀ i j, φ (Y i j) = φ p ^ s * y i j) (k : β × β) :
      φ (num X Y k) = φ p ^ (2*s) * val x y k := by
    have h := minorIdentity_split (φ p) s (fun j => x k.1 j) (fun _ => 0)
      (fun j => u j k.2) (fun j => v k.1 j) (fun j => y j k.2) (fun _ => 0)
      ((1 : Matrix β β K) k.1 k.2)
    simpa [num, val, Matrix.mul_apply, Matrix.one_apply, ex, ey, eu, ev, apply_ite] using h
  have near (k : β × β) :
      p^N ∣ num A C k - num B D k := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    simp only [num, Matrix.add_apply, Matrix.mul_apply, map_sub, map_add, map_sum,
      map_mul, hA, hC]
  intro i j
  obtain ⟨z,hz⟩ := minorFraction_precision φ p hp Finset.univ (num A C) (num B D)
    (val a c) (val b d) N s hs (fun k _ => near k)
    (fun k _ => clear A C a c ea ec k) (fun k _ => clear B D b d eb ed k)
    (i,j) (Finset.mem_univ _)
  exact ⟨z, by simpa only [val, split, sub_self, Matrix.zero_apply, sub_zero] using hz⟩

end Q473Plus.Lie.Grid

