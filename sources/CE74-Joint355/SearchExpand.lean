import SearchBlock

namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

noncomputable def coeffPoly (c : R → F) (x : I → Ω) :
    List (Formula R I) → Polynomial Ω
  | [] => 0
  | a :: l => Polynomial.C (MvPolynomial.aeval x (a.poly c)) + Polynomial.X * coeffPoly c x l

def addCoeffs : List (Formula R I) → List (Formula R I) → List (Formula R I)
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: k => .add a b :: addCoeffs l k

def negCoeffs (zero : R) (l : List (Formula R I)) :=
  l.map (fun a => Formula.sub (.coeff zero) a)

def mulCoeffs (zero : R) : List (Formula R I) → List (Formula R I) → List (Formula R I)
  | [], _ => []
  | a :: l, k => addCoeffs (k.map (Formula.mul a)) (.coeff zero :: mulCoeffs zero l k)

def expand (zero one : R) : Formula R (Option I) → List (Formula R I)
  | .coeff a => [.coeff a]
  | .var none => [.coeff zero, .coeff one]
  | .var (some i) => [.var i]
  | .sub a b => addCoeffs (expand zero one a) (negCoeffs zero (expand zero one b))
  | .add a b => addCoeffs (expand zero one a) (expand zero one b)
  | .mul a b => mulCoeffs zero (expand zero one a) (expand zero one b)

theorem coeffPoly_add (c : R → F) (x : I → Ω) (l k : List (Formula R I)) :
    coeffPoly c x (addCoeffs l k) = coeffPoly c x l + coeffPoly c x k := by
  induction l generalizing k with
  | nil => simp [addCoeffs,coeffPoly]
  | cons a l ih =>
    cases k with
    | nil => simp [addCoeffs,coeffPoly]
    | cons b k =>
      simp only [addCoeffs,coeffPoly,Formula.poly,map_add,ih]
      ring

theorem coeffPoly_neg (zero : R) (c : R → F) (hzero : c zero = 0)
    (x : I → Ω) (l : List (Formula R I)) :
    coeffPoly c x (negCoeffs zero l) = -coeffPoly c x l := by
  unfold negCoeffs
  induction l with
  | nil => simp [coeffPoly]
  | cons a l ih =>
    simp only [List.map_cons,coeffPoly,Formula.poly,map_sub,hzero,map_zero,ih]
    ring

theorem coeffPoly_scale (c : R → F) (x : I → Ω) (a : Formula R I) (l : List (Formula R I)) :
    coeffPoly c x (l.map (Formula.mul a)) =
      Polynomial.C (MvPolynomial.aeval x (a.poly c)) * coeffPoly c x l := by
  induction l with
  | nil => simp [coeffPoly]
  | cons b l ih =>
    simp only [List.map_cons,coeffPoly,Formula.poly,map_mul,ih]
    ring

theorem coeffPoly_mul (zero : R) (c : R → F) (hzero : c zero = 0)
    (x : I → Ω) (l k : List (Formula R I)) :
    coeffPoly c x (mulCoeffs zero l k) = coeffPoly c x l * coeffPoly c x k := by
  induction l with
  | nil => simp [mulCoeffs,coeffPoly]
  | cons a l ih =>
    rw [mulCoeffs,coeffPoly_add,coeffPoly_scale,coeffPoly,coeffPoly,ih]
    simp only [Formula.poly,hzero,map_zero]
    ring

theorem expand_spec (zero one : R) (c : R → F) (hzero : c zero = 0) (hone : c one = 1)
    (f : Formula R (Option I)) (x : I → Ω) (y : Ω) :
    (coeffPoly c x (expand zero one f)).eval y =
      MvPolynomial.aeval (fun i => Option.elim i y x) (f.poly c) := by
  induction f with
  | coeff a => simp [expand,coeffPoly,Formula.poly]
  | var i => cases i <;> simp [expand,coeffPoly,Formula.poly,hzero,hone,Option.elim]
  | sub a b ha hb =>
    rw [expand,coeffPoly_add,coeffPoly_neg zero c hzero,Polynomial.eval_add,
      Polynomial.eval_neg,ha,hb,Formula.poly,map_sub,sub_eq_add_neg]
  | add a b ha hb =>
    rw [expand,coeffPoly_add,Polynomial.eval_add,ha,hb,Formula.poly,map_add]
  | mul a b ha hb =>
    rw [expand,coeffPoly_mul zero c hzero,Polynomial.eval_mul,ha,hb,Formula.poly,map_mul]

#print axioms expand_spec
end Q473Plus.Effect.FiniteProof
