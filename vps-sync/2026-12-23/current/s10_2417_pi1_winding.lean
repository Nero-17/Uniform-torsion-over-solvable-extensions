import Mathlib

noncomputable section
namespace Q473.CE74.Winding
open scoped Real
set_option maxHeartbeats 1200000

abbrev Disc := {z : ℂ // z ≠ 0 ∧ ‖z‖ < 1}
abbrev P (r : ℕ) := Fin r → Disc
abbrev L (r : ℕ) := Fin r → ℤ
variable {r : ℕ}

def turn (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * (2 * Real.pi * Complex.I))

lemma turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  unfold turn
  have e : (x : ℂ) * (2 * Real.pi * Complex.I) =
      ((x * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma turn_shift (x : ℝ) (n : ℤ) : turn ((n : ℝ) + x) = turn x := by
  unfold turn
  rw [Complex.ofReal_add, Complex.ofReal_intCast, add_mul, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

lemma turn_ne (x : ℝ) : turn x ≠ 0 := Complex.exp_ne_zero _

lemma turn_cont : Continuous turn := by
  unfold turn
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

def spin (z : Disc) (x : ℝ) : Disc :=
  ⟨z.val * turn x, mul_ne_zero z.property.1 (turn_ne x),
    by rw [norm_mul, turn_norm, mul_one]; exact z.property.2⟩

lemma spin_val (z : Disc) (x : ℝ) : (spin z x).val = z.val * turn x := rfl

lemma spin_cont (z : Disc) : Continuous (spin z) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : ℝ => z.val * turn x)
  exact continuous_const.mul turn_cont

lemma spin_int (z : Disc) (n : ℤ) : z = spin z (n : ℝ) := by
  apply Subtype.ext
  rw [spin_val]
  unfold turn
  rw [Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I, mul_one]

def rotate (z : P r) : C((Fin r → ℝ), P r) where
  toFun x i := spin (z i) (x i)
  continuous_toFun := continuous_pi fun i => (spin_cont (z i)).comp (continuous_apply i)

def inc (a : L r) : Fin r → ℝ := fun i => a i

lemma endpoint (z : P r) (a : L r) : z = rotate z (inc a) := by
  funext i
  exact spin_int (z i) (a i)

def line (a b : L r) : Path (inc a) (inc b) where
  toFun t i := (a i : ℝ) + (t : ℝ) * ((b i : ℝ) - a i)
  continuous_toFun := by fun_prop
  source' := by funext i; simp [inc]
  target' := by funext i; simp [inc]

def arc (z : P r) (a b : L r) : Path z z :=
  ((line a b).map (rotate z).continuous).cast (endpoint z a) (endpoint z b)

def loop (z : P r) (a : L r) := arc z 0 a

lemma loop_apply (z : P r) (a : L r) (t : unitInterval) (i : Fin r) :
    (loop z a t i).val = (z i).val * turn ((t : ℝ) * a i) := by
  change (z i).val * turn (((0 : L r) i : ℝ) + (t : ℝ) * ((a i : ℝ) - (0 : L r) i)) = _
  simp

lemma translated (z : P r) (a b : L r) : arc z a (a + b) = loop z b := by
  apply Path.ext
  funext t i
  apply Subtype.ext
  rw [loop_apply]
  change (z i).val * turn ((a i : ℝ) + (t : ℝ) * (((a + b) i : ℝ) - a i)) = _
  rw [turn_shift]
  simp

lemma concat (z : P r) (a b : L r) :
    (loop z (a+b)).Homotopic ((loop z a).trans (loop z b)) := by
  have h : Path.Homotopic (line 0 (a+b)) ((line 0 a).trans (line a (a+b))) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have e := Path.Homotopic.Quotient.eq.mpr (h.map (rotate z))
  rw [Path.map_trans] at e
  have k := congrArg (fun q => Path.Homotopic.Quotient.cast q
    (endpoint z 0) (endpoint z (a+b))) e
  simp only [← Path.Homotopic.Quotient.mk_cast] at k
  rw [← translated z a b]
  exact Path.Homotopic.Quotient.eq.mp k

def cls (z : P r) (a : L r) : FundamentalGroup (P r) z :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop z a))

lemma cls_add (z : P r) (a b : L r) : cls z (a+b) = cls z a * cls z b := by
  rw [add_comm]
  exact congrArg (fun q : Path.Homotopic.Quotient z z => FundamentalGroup.fromPath q)
    (Path.Homotopic.Quotient.eq.mpr (concat z b a))

def winding (z : P r) : Multiplicative (L r) →* FundamentalGroup (P r) z where
  toFun a := cls z a.toAdd
  map_mul' a b := cls_add z a.toAdd b.toAdd
  map_one' := by
    change cls z 0 = 1
    have e : cls z 0 * cls z 0 = cls z 0 * 1 := by rw [← cls_add, add_zero, mul_one]
    exact mul_left_cancel e

def basis (i : Fin r) : L r := fun j => if j = i then 1 else 0
def meridian (z : P r) (i : Fin r) := cls z (basis i)

lemma meridian_path (z : P r) (i j : Fin r) (t : unitInterval) :
    (loop z (basis i) t j).val = if j = i then (z i).val * turn t else (z j).val := by
  rw [loop_apply]
  by_cases h : j = i <;> simp [basis, h, turn]

lemma commute (z : P r) (i j : Fin r) : Commute (meridian z i) (meridian z j) := by
  change cls z (basis i) * cls z (basis j) = cls z (basis j) * cls z (basis i)
  rw [← cls_add, ← cls_add, add_comm]

lemma ray (z : P r) (v : Fin r → ℕ) :
    cls z (fun i => (v i : ℤ)) =
      ((Finset.univ : Finset (Fin r)).toList.map (fun i => meridian z i ^ v i)).prod := by
  have aux : ∀ l : List (Fin r), l.Nodup →
      cls z (fun j => if j ∈ l then (v j : ℤ) else 0) =
        (l.map (fun i => meridian z i ^ v i)).prod := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.not_mem_nil, ite_false, List.map_nil, List.prod_nil]
      exact (winding z).map_one
    | cons i l ih =>
      obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
      have e : (fun j => if j ∈ i :: l then (v j : ℤ) else 0) =
          v i • basis i + (fun j => if j ∈ l then (v j : ℤ) else 0) := by
        funext j
        by_cases h : j = i
        · subst j; simp [basis, hi]
        · simp [basis, h]
      rw [e, cls_add, ih hn, List.map_cons, List.prod_cons]
      have hp : ∀ n : ℕ, cls z (n • basis i) = meridian z i ^ n := by
        intro n
        induction n with
        | zero =>
          rw [zero_smul, pow_zero]
          exact (winding z).map_one
        | succ n ih' =>
          rw [succ_nsmul, cls_add, ih', pow_succ]
          rfl
      rw [hp]
  simpa using aux (Finset.univ : Finset (Fin r)).toList (Finset.nodup_toList (Finset.univ : Finset (Fin r)))

end Q473.CE74.Winding
