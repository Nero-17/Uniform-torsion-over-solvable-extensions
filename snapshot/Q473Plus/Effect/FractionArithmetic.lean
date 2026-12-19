import Q473Plus.Effect.FieldFractionTest
namespace Q473Plus.Effect.Payload.FractionPair
open Atlas
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

def coeff (a : K) : FractionPair K n := (.coeff a, .coeff 1)

def add (p q : FractionPair K n) : FractionPair K n :=
  (.add (.mul p.1 q.2) (.mul q.1 p.2), .mul p.2 q.2)

def sub (p q : FractionPair K n) : FractionPair K n :=
  (.sub (.mul p.1 q.2) (.mul q.1 p.2), .mul p.2 q.2)

def mul (p q : FractionPair K n) : FractionPair K n := (.mul p.1 q.1, .mul p.2 q.2)

def neg (p : FractionPair K n) : FractionPair K n := (.sub (.coeff 0) p.1, p.2)

def inv (test : Formula K (Fin n) → Bool) (p : FractionPair K n) : FractionPair K n :=
  if test p.1 then coeff 0 else (p.2,p.1)

def div (test : Formula K (Fin n) → Bool) (p q : FractionPair K n) : FractionPair K n :=
  mul p (inv test q)

def pow (p : FractionPair K n) : ℕ → FractionPair K n
  | 0 => coeff 1
  | k+1 => mul (pow p k) p

theorem coeff_rep (x : Fin n → F) (a : K) :
    representsFraction x (coeff a) (algebraMap K F a) := by
  simp [representsFraction, coeff, chartExpression]

variable {x : Fin n → F} {p q : FractionPair K n} {a b : F} {test : Formula K (Fin n) → Bool}

theorem add_rep (hp : representsFraction x p a) (hq : representsFraction x q b) :
    representsFraction x (add p q) (a+b) := by
  refine ⟨mul_ne_zero hp.1 hq.1, ?_⟩
  simp only [add, chartExpression, hp.2, hq.2]
  rw [div_add_div _ _ hp.1 hq.1]
  ring

theorem sub_rep (hp : representsFraction x p a) (hq : representsFraction x q b) :
    representsFraction x (sub p q) (a-b) := by
  refine ⟨mul_ne_zero hp.1 hq.1, ?_⟩
  simp only [sub, chartExpression, hp.2, hq.2]
  rw [div_sub_div _ _ hp.1 hq.1]
  ring

theorem mul_rep (hp : representsFraction x p a) (hq : representsFraction x q b) :
    representsFraction x (mul p q) (a*b) := by
  refine ⟨mul_ne_zero hp.1 hq.1, ?_⟩
  simp only [mul, chartExpression, hp.2, hq.2, div_mul_div_comm]

theorem neg_rep (hp : representsFraction x p a) : representsFraction x (neg p) (-a) := by
  refine ⟨hp.1, ?_⟩
  simp [neg, chartExpression, hp.2, neg_div]

theorem inv_rep (hz : ∀ u, test u = true ↔ chartExpression x u = 0)
    (hp : representsFraction x p a) : representsFraction x (inv test p) a⁻¹ := by
  unfold inv
  split
  · next h =>
      rw [hp.2, (hz _).mp h, zero_div, inv_zero]
      simpa only [map_zero] using coeff_rep x (0 : K)
  · next h =>
      refine ⟨mt (hz _).mpr h, ?_⟩
      rw [hp.2, inv_div]

theorem div_rep (hz : ∀ u, test u = true ↔ chartExpression x u = 0)
    (hp : representsFraction x p a) (hq : representsFraction x q b) :
    representsFraction x (div test p q) (a/b) := by
  rw [div_eq_mul_inv]
  exact mul_rep hp (inv_rep hz hq)

theorem pow_rep (hp : representsFraction x p a) (k : ℕ) : representsFraction x (pow p k) (a^k) := by
  induction k with
  | zero => simpa only [pow, pow_zero, map_one] using coeff_rep x (1 : K)
  | succ k ih =>
    rw [pow,pow_succ]
    exact mul_rep ih hp

end Q473Plus.Effect.Payload.FractionPair
