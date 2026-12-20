import AtlasSectionTestList19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 1200000
variable {K L Ω R F : Type} [Field K] [Field L] [Field Ω] [CommRing R] [IsDomain R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] [Field F] {b c r : ℕ}
def crossPow22 (T : Formula K (Fin b ⊕ Fin c)) : ℕ → Formula K (Fin b ⊕ Fin c)
  | 0 => .coeff 1
  | e+1 => .mul (crossPow22 T e) T

theorem crossPow22_eval (y : Fin c → L) (x : Fin b → R)
    (T : Formula K (Fin b ⊕ Fin c)) (e : ℕ) :
    chartExpression x (specializeGraphParameter y (crossPow22 T e)) =
      chartExpression x (specializeGraphParameter y T) ^ e := by
  induction e with
  | zero => simp [crossPow22, specializeGraphParameter, chartExpression]
  | succ e ih => simp only [crossPow22, specializeGraphParameter, chartExpression, ih, pow_succ]

def crossQuery22 (E : List (Formula K (Fin b ⊕ Fin c)))
    (P Q H Pi Qi Hi T D : Formula K (Fin b ⊕ Fin c)) (e : ℕ) : Query K (Fin c) :=
  sectionTests19 E (fun _ : Fin 1 => .sub
    (.mul (.mul (.mul P H) (crossPow22 T e)) Qi)
    (.mul (.mul (.mul Pi Hi) Q) (crossPow22 D e))) (fun i : Fin 0 => Fin.elim0 i)

theorem crossQuery22_iff (y : Fin c → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (P Q H Pi Qi Hi T D : Formula K (Fin b ⊕ Fin c)) (e : ℕ)
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (φ : R →+* F) (hφ : Function.Injective φ)
    (p q h pi qi hi t d : F) (hd : d ≠ 0)
    (hp : φ (chartExpression x (specializeGraphParameter y P)) = p * d)
    (hq : φ (chartExpression x (specializeGraphParameter y Q)) = q * d)
    (hh : φ (chartExpression x (specializeGraphParameter y H)) = h * d)
    (hpi : φ (chartExpression x (specializeGraphParameter y Pi)) = pi * d)
    (hqi : φ (chartExpression x (specializeGraphParameter y Qi)) = qi * d)
    (hhi : φ (chartExpression x (specializeGraphParameter y Hi)) = hi * d)
    (ht : φ (chartExpression x (specializeGraphParameter y T)) = t * d)
    (hD : φ (chartExpression x (specializeGraphParameter y D)) = d) :
    Query.holds id (crossQuery22 E P Q H Pi Qi Hi T D e) (algebraMap L Ω ∘ y) ↔
      p * h * t ^ e * qi = pi * hi * q := by
  rw [crossQuery22, sectionTests19_iff y _ _ _ x full rel]
  simp only [specializeGraphParameter, chartExpression, crossPow22_eval, sub_eq_zero,
    forall_const, IsEmpty.forall_iff, and_true]
  rw [← hφ.eq_iff]
  simp only [map_mul, map_pow, hp, hq, hh, hpi, hqi, hhi, ht, hD, mul_pow]
  have nz : d * d * d * d ^ e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd hd) hd) (pow_ne_zero e hd)
  conv => rhs; rw [← mul_left_inj' nz]
  apply iff_of_eq
  congr 1 <;> ac_rfl

def crossFamily22 (E : List (Formula K (Fin b ⊕ Fin c)))
    (P Q H T : Fin r → Formula K (Fin b ⊕ Fin c)) (D : Formula K (Fin b ⊕ Fin c))
    (e : ℕ) (i : Fin r) : Query K (Fin c) :=
  overlapConj 1 fun j => crossQuery22 E (P j) (Q j) (H j) (P i) (Q i) (H i) (T j) D e

theorem crossFamily22_iff (y : Fin c → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (P Q H T : Fin r → Formula K (Fin b ⊕ Fin c)) (D : Formula K (Fin b ⊕ Fin c))
    (e : ℕ) (i : Fin r)
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y)))
    (φ : R →+* F) (hφ : Function.Injective φ)
    (p q h t : Fin r → F) (d : F) (hd : d ≠ 0)
    (hp : ∀ j, φ (chartExpression x (specializeGraphParameter y (P j))) = p j * d)
    (hq : ∀ j, φ (chartExpression x (specializeGraphParameter y (Q j))) = q j * d)
    (hh : ∀ j, φ (chartExpression x (specializeGraphParameter y (H j))) = h j * d)
    (ht : ∀ j, φ (chartExpression x (specializeGraphParameter y (T j))) = t j * d)
    (hD : φ (chartExpression x (specializeGraphParameter y D)) = d) :
    Query.holds id (crossFamily22 E P Q H T D e i) (algebraMap L Ω ∘ y) ↔
      ∀ j, p j * h j * (t j) ^ e * q i = p i * h i * q j := by
  rw [crossFamily22, overlapConj_base]
  exact forall_congr' fun j => crossQuery22_iff y E (P j) (Q j) (H j) (P i) (Q i) (H i)
    (T j) D e x full rel φ hφ (p j) (q j) (h j) (p i) (q i) (h i) (t j) d hd
    (hp j) (hq j) (hh j) (hp i) (hq i) (hh i) (ht j) hD
#print axioms crossFamily22_iff
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
