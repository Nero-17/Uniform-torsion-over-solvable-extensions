import Mathlib
namespace Q473.ComposeGrowth


namespace Q473.S08.L2091

open Polynomial

/-- The finite set includes the chosen inverse as well as the entries of u, P and Q.
The last clause applies to every monic descent to the common localization. -/
theorem conditional {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    (S : Set L) [Finite S] (hS : ∀ x ∈ S, IsAlgebraic K x) :
    let E := IntermediateField.adjoin K S
    FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧
      ∃ b : PowerBasis K E, ∃ f : K[X],
        f = minpoly K b.gen ∧ f.Monic ∧ 0 < f.natDegree ∧
        Nonempty (AdjoinRoot f ≃ₐ[K] E) ∧
        ∀ (R : Type*) [CommRing R] [Nontrivial R] (ι : R →+* K)
          (g : R[X]), g.Monic → g.map ι = f →
          Module.Free R (AdjoinRoot g) ∧ Module.Finite R (AdjoinRoot g) ∧
          (∃ c : PowerBasis R (AdjoinRoot g), c.gen = AdjoinRoot.root g ∧
            c.dim = f.natDegree) ∧ 0 < Module.finrank R (AdjoinRoot g) := by
  let E := IntermediateField.adjoin K S
  letI hfin : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (S := S) fun x hx => (hS x hx).isIntegral
  let b := Field.powerBasisOfFiniteOfSeparable K E
  let f := minpoly K b.gen
  have hm : f.Monic := minpoly.monic b.isIntegral_gen
  have hp : 0 < f.natDegree := minpoly.natDegree_pos b.isIntegral_gen
  refine ⟨hfin, inferInstance, b, f, rfl, hm, hp, ?_, ?_⟩
  · exact ⟨(AdjoinRoot.powerBasis hm.ne_zero).equivOfMinpoly b
      (AdjoinRoot.minpoly_powerBasis_gen_of_monic hm hm.ne_zero)⟩
  · intro R _ _ ι g hg he
    have hd : g.natDegree = f.natDegree := (hg.natDegree_map ι).symm.trans
      (congrArg Polynomial.natDegree he)
    refine ⟨hg.free_adjoinRoot, hg.finite_adjoinRoot,
      ⟨AdjoinRoot.powerBasis' hg, rfl, hd⟩, ?_⟩
    rw [(AdjoinRoot.powerBasis' hg).finrank]
    change 0 < g.natDegree
    exact hp.trans_eq hd.symm

end Q473.S08.L2091



namespace Q473.Aux2091
open Polynomial

variable (A : Type*) [CommRing A] [IsDomain A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

def Cleared (q : A) (p : K[X]) : Prop :=
  ∀ n : ℕ, ∃ a : A, algebraMap A K a = algebraMap A K q * p.coeff n

theorem clearFamily {ι : Type*} [Finite ι] (p : ι → K[X]) :
    ∃ q : A, q ≠ 0 ∧ ∀ i, Cleared A q (p i) := by
  classical
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A)
    (fun j : Σ i : ι, ↥(p i).support => (p j.1).coeff j.2.val)
  refine ⟨q.val, nonZeroDivisors.ne_zero q.property, ?_⟩
  intro i n
  by_cases h : n ∈ (p i).support
  · obtain ⟨a, ha⟩ := hq ⟨i, n, h⟩
    exact ⟨a, ha.trans (Algebra.smul_def q.val ((p i).coeff n))⟩
  · have he : (p i).coeff n = 0 := by
      by_contra hn
      exact h (Polynomial.mem_support_iff.mpr hn)
    exact ⟨0, by simp [he]⟩

theorem clearMonicIdentities {ι κ : Type*} [Finite ι] [Finite κ]
    (f : K[X]) (hf : f.Monic) (entries : κ → K[X])
    (L R : ι → K[X]) (h : ∀ i, (L i - R i) %ₘ f = 0) :
    ∃ q : A, q ≠ 0 ∧ Cleared A q f ∧ (∀ j, Cleared A q (entries j)) ∧
      ∃ w : ι → K[X], ∀ i, L i - R i = f * w i ∧
        Cleared A q (L i) ∧ Cleared A q (R i) ∧ Cleared A q (w i) := by
  classical
  have hd : ∀ i, ∃ w : K[X], L i - R i = f * w :=
    fun i => (Polynomial.modByMonic_eq_zero_iff_dvd hf).mp (h i)
  choose w hw using hd
  let family : Option (κ ⊕ (ι ⊕ (ι ⊕ ι))) → K[X] :=
    fun t => t.elim f (Sum.elim entries (Sum.elim L (Sum.elim R w)))
  obtain ⟨q, hq, hc⟩ := clearFamily A family
  exact ⟨q, hq, hc none, fun j => hc (some (.inl j)), w, fun i =>
    ⟨hw i, hc (some (.inr (.inl i))), hc (some (.inr (.inr (.inl i)))),
      hc (some (.inr (.inr (.inr i))))⟩⟩

#print axioms clearMonicIdentities
end Q473.Aux2091



namespace Q473.ClosedReturn2106

/-- F n and U n denote valuation at least n and strictly above n.
W packages the extension and the three witnesses together. -/
theorem transfer {G W : Type*} [AddCommGroup G]
    (F U : ℤ → AddSubgroup G) (dec : Antitone F)
    (strict : ∀ i, F (i+1) ≤ U i)
    (c t : ℤ) (bounded : W → ℤ → Prop)
    (L L' R R' H H' : W → G)
    (ind : ∃ w s, 1 ≤ s ∧ s ≤ c*(t+1) ∧ bounded w s ∧
      L' w ∉ U s ∧ R' w ∈ F (10*s) ∧ H' w ∈ F (4*s))
    (change : ∀ w s, 1 ≤ s → s ≤ c*(t+1) → bounded w s →
      L w - L' w ∈ F (20*c*(t+1)-2*s) ∧
      R w - R' w ∈ F (20*c*(t+1)-2*s) ∧
      H w - H' w ∈ F (20*c*(t+1)-2*s)) :
    ∃ w s, 1 ≤ s ∧ s ≤ c*(t+1) ∧ bounded w s ∧
      L w ∉ U s ∧ R w ∈ F (10*s) ∧ H w ∈ F (4*s) := by
  obtain ⟨w,s,hs,hc,hb,hl,hr,hh⟩ := ind
  obtain ⟨dl,dr,dh⟩ := change w s hs hc hb
  have depth : 10*s ≤ 20*c*(t+1)-2*s := by
    rw [mul_assoc 20 c (t+1)]
    omega
  refine ⟨w,s,hs,hc,hb,?_,?_,?_⟩
  · intro bad
    have d := strict s (dec (show s+1 ≤ 20*c*(t+1)-2*s by omega) dl)
    apply hl
    simpa only [sub_sub_cancel] using (U s).sub_mem bad d
  · simpa only [sub_add_cancel] using (F (10*s)).add_mem (dec depth dr) hr
  · have h : 4*s ≤ 20*c*(t+1)-2*s := by omega
    simpa only [sub_add_cancel] using (F (4*s)).add_mem (dec h dh) hh

end Q473.ClosedReturn2106



namespace Q473Plus.S08

theorem conditional2117 {K : Type*} [Field K]
    (P : K → ℤ → Prop) (v : K → ℤ)
    (zero : ∀ z, P 0 z)
    (ord : ∀ y : K, y ≠ 0 → ∀ z, P y z ↔ z ≤ v y)
    (add : ∀ y w z, P y z → P w z → P (y + w) z)
    (mul : ∀ y w a b, P y a → P w b → P (y * w) (a + b))
    (pow : ∀ y a, P y a → ∀ i : ℕ, P (y ^ i) ((i : ℤ) * a))
    (vp : ∀ y : K, y ≠ 0 → ∀ i : ℕ, v (y ^ i) = (i : ℤ) * v y)
    (vm : ∀ y w : K, y ≠ 0 → w ≠ 0 → v (y * w) = v y + v w)
    (x q : K) (hq : q ≠ 0) (n D : ℕ) (B : ℤ) (hB : 0 ≤ B) (hQ : v q < B)
    (c b : ℕ → K) (e : ℕ → ℕ)
    (he : ∀ i < n, e i ≤ D)
    (hc : ∀ i < n, P (c i * q ^ e i) 0)
    (root : x ^ n = ∑ i ∈ Finset.range n, c i * x ^ i)
    (hb : ∀ i < n, P (b i) 0) :
    P x (-(D : ℤ) * B) ∧
    P (∑ i ∈ Finset.range n, b i * x ^ i) ((n : ℤ) * (-(D : ℤ) * B)) := by
  have weaken : ∀ y a z, P y a → z ≤ a → P y z := by
    intro y a z ha hz
    by_cases hy : y = 0
    · subst y
      exact zero _
    exact (ord y hy z).mpr (hz.trans ((ord y hy a).mp ha))
  have sum : ∀ (s : Finset ℕ) (f : ℕ → K) z,
      (∀ i ∈ s, P (f i) z) → P (∑ i ∈ s, f i) z := by
    intro s f z
    induction s using Finset.induction_on with
    | empty => intro _; simpa using zero z
    | @insert i s hi ih =>
      intro h
      rw [Finset.sum_insert hi]
      exact add _ _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
  let L := -(D : ℤ) * B
  have hL : L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) hB
  have coeff (i : ℕ) (hi : i < n) : P (c i) L := by
    by_cases h : c i = 0
    · rw [h]
      exact zero _
    have hq' := pow_ne_zero (e i) hq
    have hm := (ord _ (mul_ne_zero h hq') 0).mp (hc i hi)
    rw [vm _ _ h hq', vp _ hq] at hm
    have ht := mul_le_mul_of_nonneg_left hQ.le (Int.ofNat_nonneg (e i))
    have hu := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (he i hi)) hB
    apply (ord _ h _).mpr
    dsimp [L]
    linarith
  have hx : P x L := by
    by_cases h : x = 0
    · rw [h]
      exact zero _
    apply (ord _ h _).mpr
    by_contra! bad
    have htop : P (x ^ n) ((n : ℤ) * v x + 1) := by
      rw [root]
      apply sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      apply weaken _ _ _ (mul _ _ _ _ (coeff i hi')
        (pow x _ ((ord x h _).mpr le_rfl) i))
      have step := mul_le_mul_of_nonpos_right
        (show (i : ℤ) + 1 ≤ (n : ℤ) by omega) (bad.le.trans hL)
      linarith
    have hh := (ord _ (pow_ne_zero n h) _).mp htop
    rw [vp x h] at hh
    omega
  refine ⟨hx, sum _ _ _ ?_⟩
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply weaken _ _ _ (mul _ _ _ _ (hb i hi') (pow x L hx i))
  rw [zero_add]
  exact mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr hi'.le) hL

end Q473Plus.S08



namespace Q473.Specialise2117

/-- W packages the extension, root and all coordinates. The same W satisfies
the equations and every bound, including the distinguished inverse. -/
theorem uniform_bounds
    {R B E J X W : Type*} [Fintype R] [Fintype B] [Fintype E] [Fintype J]
    (inv : J) (ord : W → J → ℤ)
    (valid : R → B → E → X → ℕ → Prop)
    (eqns : R → B → E → X → ℕ → W → Prop)
    (cost : R → B → E → J → ℕ)
    (specialise : ∀ r b e x t, valid r b e x t →
      ∃ w, eqns r b e x t w ∧ ∀ j, -(cost r b e j : ℤ) * ((t : ℤ) + 1) ≤ ord w j) :
    ∃ C : ℕ, ∀ r b e x t, valid r b e x t →
      ∃ w, eqns r b e x t w ∧
        -(C : ℤ) * ((t : ℤ) + 1) ≤ ord w inv ∧
        ∀ j, -(C : ℤ) * ((t : ℤ) + 1) ≤ ord w j := by
  classical
  let f : R × B × E × J → ℕ := fun p => cost p.1 p.2.1 p.2.2.1 p.2.2.2
  let C := Finset.univ.sup f
  refine ⟨C, ?_⟩
  intro r b e x t h
  obtain ⟨w, hw, hv⟩ := specialise r b e x t h
  have bound (j : J) : -(C : ℤ) * ((t : ℤ) + 1) ≤ ord w j := by
    have hc : cost r b e j ≤ C :=
      Finset.le_sup (f := f) (Finset.mem_univ (r, b, e, j))
    exact le_trans (mul_le_mul_of_nonneg_right
      (neg_le_neg (Int.ofNat_le.mpr hc)) (by positivity)) (hv j)
  exact ⟨w, hw, bound inv, bound⟩

end Q473.Specialise2117
#print axioms Q473.Specialise2117.uniform_bounds



namespace Q473Plus.S08

theorem conditional2128 {U V W : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] (R : U → V) (P : V → U) (D : U → V)
    (E : V → W) (Q : W →+ V) (B : U → V)
    (F : ℤ → U → Prop) (G : ℤ → V → Prop)
    (u : U) (r s : ℤ) (hs : 1 ≤ s) (hr : 10 * s ≤ r)
    (res : G r (R u)) (bianchi : E (R u) = 0)
    (expand : ∀ x, R (u - x) = R u - D x + B x)
    (pBound : ∀ n y, G n y → F (n - s) (P y))
    (hom : ∀ n y, G n y → G (n + 4 * s) (D (P y) + Q (E y) - y))
    (quad : ∀ n x, F n x → G (2 * n) (B x))
    (mono : ∀ m n y, m ≤ n → G n y → G m y)
    (neg : ∀ n y, G n y → G n (-y))
    (add : ∀ n y z, G n y → G n z → G n (y + z)) :
    F (r - s) (P (R u)) ∧ G (2 * r - 2 * s) (B (P (R u))) ∧
      G (r + 4 * s) (R (u - P (R u))) := by
  have hp := pBound r (R u) res
  have hb := quad (r - s) _ hp
  rw [mul_sub] at hb
  have he := neg _ _ (hom r (R u) res)
  rw [bianchi, map_zero, add_zero, neg_sub] at he
  refine ⟨hp, hb, ?_⟩
  rw [expand]
  exact add _ _ _ he (mono _ (2 * r - 2 * s) _ (by omega) hb)

end Q473Plus.S08



namespace Q473.Homotopy2128

/-- Congruences of order k are written C k. R and H bound the residual
and the homotopy defect respectively. F is the fixed-P Newton update. -/
theorem iterate_limit {X : Type*} (s : ℕ) (hs : 0 < s)
    (C : ℕ → X → X → Prop) (R H : ℕ → X → Prop)
    (bounded lambdaUpper exactMap : X → Prop) (F : X → X) (a : X)
    (refl : ∀ k x, C k x x)
    (trans : ∀ k x y z, C k x y → C k y z → C k x z)
    (weak : ∀ k j x y, k ≤ j → C j x y → C k x y)
    (complete : ∀ u : ℕ → X, (∀ k m n, k ≤ m → m ≤ n → C k (u m) (u n)) →
      ∃ b, ∀ k, ∃ N, ∀ n, N ≤ n → C k (u n) b)
    (initR : R (10*s) a) (initH : H (4*s) a)
    (initB : bounded a) (initL : lambdaUpper a)
    (corr : ∀ r x, 10*s ≤ r → R r x → C (r-s) x (F x))
    (linear : ∀ k x y, C (k+s) x y → H k x → H k y)
    (expand : ∀ r x, 10*s ≤ r → H (4*s) x → R r x →
      R (min (r+4*s) (2*r-2*s)) (F x))
    (down : ∀ k j x, k ≤ j → R j x → R k x)
    (stableB : ∀ x y, C (9*s) x y → bounded x → bounded y)
    (stableL : ∀ x y, C (9*s) x y → lambdaUpper x → lambdaUpper y)
    (cont : ∀ k x y, C (k+s) x y → R (k+s) x → R k y)
    (sep : ∀ y, (∀ k, R k y) → exactMap y) :
    ∃ u : ℕ → X, ∃ b, u 0 = a ∧ (∀ n, u (n+1) = F (u n)) ∧
      (∀ n, H (4*s) (u n) ∧ R (10*s+n) (u n)) ∧
      (∀ k, ∃ N, ∀ n, N ≤ n → C k (u n) b) ∧
      exactMap b ∧ bounded b ∧ lambdaUpper b := by
  let u : ℕ → X := Nat.rec a (fun _ x => F x)
  have inv (n : ℕ) : H (4*s) (u n) ∧ R (10*s+n) (u n) := by
    induction n with
    | zero => exact ⟨initH, initR⟩
    | succ n ih =>
      have hc := corr (10*s+n) (u n) (by omega) ih.2
      have hr := expand (10*s+n) (u n) (by omega) ih.1 ih.2
      change H (4*s) (F (u n)) ∧ R (10*s+n.succ) (F (u n))
      exact ⟨linear _ _ _ (weak (4*s+s) (10*s+n-s) _ _ (by omega) hc) ih.1,
        down _ _ _ (by omega) hr⟩
  have tailC (k m n : ℕ) (hk : k ≤ 9*s+m) (hm : m ≤ n) : C k (u m) (u n) := by
    induction n, hm using Nat.le_induction with
    | base => exact refl _ _
    | succ n hn ih =>
      have hc := corr (10*s+n) (u n) (by omega) (inv n).2
      exact trans _ _ _ (F (u n)) ih (weak k (10*s+n-s) _ _ (by omega) hc)
  obtain ⟨b, hb⟩ := complete u (fun k m n h h' => tailC k m n (by omega) h')
  obtain ⟨N, hN⟩ := hb (9*s)
  have hab : C (9*s) a b :=
    trans _ (u 0) _ _ (tailC (9*s) 0 N (by omega) (Nat.zero_le N)) (hN N le_rfl)
  refine ⟨u, b, rfl, fun _ => rfl, inv, hb, sep b ?_, stableB _ _ hab initB,
    stableL _ _ hab initL⟩
  intro k
  obtain ⟨M, hM⟩ := hb (k+s)
  exact cont k _ _ (hM (M+k+s) (by omega))
    (down _ _ _ (by omega) (inv (M+k+s)).2)

end Q473.Homotopy2128



namespace Q473.S08_2138

-- D is the scalar-extended derived series. For p = 2 take a = 1.
theorem conditional {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (D : ℕ → Submodule R M) (br : M →ₗ[R] M →ₗ[R] M)
    (closed : ∀ i x y, x ∈ D i → y ∈ D i → br x y ∈ D (i+1))
    (p a : R) (ha : a * 2 = p)
    (E F H : M) (he : br H E = (2 : R) • E)
    (hf : br F H = (2 : R) • F) (hh : br E F = H)
    (s c t : ℕ) (hs : s ≤ c * (t+1))
    (e0 : p^s • E ∈ D 0) (f0 : p^s • F ∈ D 0) (h0 : p^s • H ∈ D 0)
    (small : M → Prop) (w : small E ∨ small F ∨ small H)
    (bound : ℕ → ℕ → Prop)
    (descend : ∀ i j x, p^j • x ∈ D i → small x → bound i (j+s))
    (mono : ∀ i m n, m ≤ n → bound i m → bound i n) (h : ℕ) :
    (∃ j : ℕ, j ≤ 2^h * (s+1) - 1 ∧ p^j • E ∈ D h ∧
      p^j • F ∈ D h ∧ p^j • H ∈ D h ∧ bound h (j+s)) ∧
    bound h ((2*c+1) * 2^h * (t+1)) := by
  have gen : ∀ i : ℕ, ∃ j : ℕ, j+1 = 2^i * (s+1) ∧
      p^j • E ∈ D i ∧ p^j • F ∈ D i ∧ p^j • H ∈ D i := by
    intro i
    induction i with
    | zero => exact ⟨s, by simp, e0, f0, h0⟩
    | succ i ih =>
      obtain ⟨j, hj, ej, fj, hj'⟩ := ih
      have step (x y z : M) (b d : R) (bd : b*d = p)
          (rel : br x y = d • z) (hx : p^j • x ∈ D i) (hy : p^j • y ∈ D i) :
          p^(2*j+1) • z ∈ D (i+1) := by
        have u := (D (i+1)).smul_mem b (closed i _ _ hx hy)
        simp only [map_smul, LinearMap.smul_apply, rel, smul_smul] at u
        rw [show p^(2*j+1) = b * (p^j * (p^j * d)) by
              rw [pow_succ, two_mul, pow_add]
              calc
                _ = p^j * p^j * (b*d) := by rw [bd]
                _ = _ := by ring]
        exact u
      refine ⟨2*j+1, ?_, step H E E a 2 ha he hj' ej,
        step F H F a 2 ha hf fj hj', step E F H p 1 (mul_one p) (by simpa using hh) ej fj⟩
      rw [pow_succ, mul_comm (2^i), mul_assoc, ← hj]
      omega
  obtain ⟨j, hj, ej, fj, hj'⟩ := gen h
  have v : bound h (j+s) := by
    rcases w with we | wf | wh
    · exact descend h j E ej we
    · exact descend h j F fj wf
    · exact descend h j H hj' wh
  refine ⟨⟨j, by omega, ej, fj, hj', v⟩, mono h _ _ ?_ v⟩
  have hp : 1 ≤ (2:ℕ)^h := by exact Nat.succ_le_of_lt (by positivity)
  have h₁ := Nat.mul_le_mul_left (2^h) hs
  have h₂ := Nat.mul_le_mul_right s hp
  have h₃ : 0 ≤ 2^h * t := Nat.zero_le _
  nlinarith

end Q473.S08_2138



namespace Q473.Descent2138

/-- S is the set of values on the original derived lattice. The order
may include infinity and fractional values. Normalization is imposed
only on scalars, never on the extended ideal. -/
theorem descend {R O Γ : Type*} [CommRing R] [CommRing O] [LinearOrder Γ]
    (ι : R →+* O) (v : R → Γ) (w : O → Γ)
    (normalized : ∀ x, w (ι x) = v x)
    (zero_max : ∀ b, b ≤ w 0)
    (ultra : ∀ x y, min (w x) (w y) ≤ w (x + y))
    (integral : ∀ a x : O, w x ≤ w (a * x))
    (S : Set R) (hS : (0 : R) ∈ S) (z : O) (b : Γ)
    (hz : z ∈ Submodule.span O (ι '' S))
    (hb : w z ≤ b) :
    ∃ x ∈ S, v x ≤ b := by
  by_contra! h
  have hzero : b < w 0 := lt_of_lt_of_le (h 0 hS) (zero_max _)
  apply (not_lt_of_ge hb)
  refine Submodule.span_induction (p := fun x _ => b < w x) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, rfl⟩
    rw [normalized]
    exact h x hx
  · exact hzero
  · intro x y _ _ hx hy
    exact lt_of_lt_of_le (lt_min hx hy) (ultra x y)
  · intro a x _ hx
    exact lt_of_lt_of_le hx (integral a x)

end Q473.Descent2138
#print axioms Q473.Descent2138.descend


open Polynomial Q473.Aux2091

theorem s08_2091 (A : Type*) [CommRing A] [IsDomain A]
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra A K] [IsFractionRing A K]
    (S : Set L) [Finite S] (hS : ∀ x ∈ S, IsAlgebraic K x)
    {ι κ : Type*} [Finite ι] [Finite κ] :
    let E := IntermediateField.adjoin K S
    FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧
    ∃ b : PowerBasis K E, ∃ f : K[X], f = minpoly K b.gen ∧ f.Monic ∧
      0 < f.natDegree ∧ Nonempty (AdjoinRoot f ≃ₐ[K] E) ∧
      ∀ (entries : κ → K[X]) (l r : ι → K[X]),
        (∀ i, (l i - r i) %ₘ f = 0) →
        ∃ q : A, q ≠ 0 ∧ Cleared A q f ∧ (∀ j, Cleared A q (entries j)) ∧
          (∃ w : ι → K[X], ∀ i, l i - r i = f * w i ∧
            Cleared A q (l i) ∧ Cleared A q (r i) ∧ Cleared A q (w i)) ∧
          ∀ (R : Type) [CommRing R] [Nontrivial R] (j : R →+* K) (g : R[X]),
            g.Monic → g.map j = f → Module.Free R (AdjoinRoot g) ∧
            Module.Finite R (AdjoinRoot g) ∧ 0 < Module.finrank R (AdjoinRoot g) := by
  obtain ⟨hfin, hsep, b, f, hf, hm, hd, he, hfree⟩ :=
    Q473.S08.L2091.conditional (K := K) S hS
  refine ⟨hfin, hsep, b, f, hf, hm, hd, he, ?_⟩
  intro entries l r eqn
  obtain ⟨q,hq,hf',hen,hw⟩ := clearMonicIdentities A f hm entries l r eqn
  refine ⟨q,hq,hf',hen,hw,?_⟩
  intro R _ _ j g mg eg
  obtain ⟨fr,fi,_,pos⟩ := hfree R j g mg eg
  exact ⟨fr,fi,pos⟩

theorem s08_2106 {G W : Type*} [AddCommGroup G]
    (F U : ℤ → AddSubgroup G) (dec : Antitone F)
    (strict : ∀ i, F (i+1) ≤ U i)
    (c t : ℤ) (bounded : W → ℤ → Prop)
    (L L' R R' H H' : W → G)
    (f g : G) (ht : t < 20*c*(t+1)) (hf : f ∉ U t)
    (diff : f - g ∈ F (20*c*(t+1)))
    (ind : g ∉ U t → ∃ w s, 1 ≤ s ∧ s ≤ c*(t+1) ∧ bounded w s ∧
      L' w ∉ U s ∧ R' w ∈ F (10*s) ∧ H' w ∈ F (4*s))
    (change : ∀ w s, 1 ≤ s → s ≤ c*(t+1) → bounded w s →
      L w - L' w ∈ F (20*c*(t+1)-2*s) ∧
      R w - R' w ∈ F (20*c*(t+1)-2*s) ∧
      H w - H' w ∈ F (20*c*(t+1)-2*s)) :
    ∃ w s, 1 ≤ s ∧ s ≤ c*(t+1) ∧ bounded w s ∧
      L w ∉ U s ∧ R w ∈ F (10*s) ∧ H w ∈ F (4*s)  := by
  have hg : g ∉ U t := by
    intro h
    apply hf
    have d := strict t (dec (show t+1 ≤ 20*c*(t+1) by omega) diff)
    simpa using (U t).add_mem d h
  exact Q473.ClosedReturn2106.transfer F U dec strict c t bounded L L' R R' H H' (ind hg) change

theorem s08_2117 {K : Type*} [Field K]
    (P : K → ℤ → Prop) (v : K → ℤ)
    (zero : ∀ z, P 0 z)
    (ord : ∀ y : K, y ≠ 0 → ∀ z, P y z ↔ z ≤ v y)
    (add : ∀ y w z, P y z → P w z → P (y + w) z)
    (mul : ∀ y w a b, P y a → P w b → P (y * w) (a + b))
    (pow : ∀ y a, P y a → ∀ i : ℕ, P (y ^ i) ((i : ℤ) * a))
    (vp : ∀ y : K, y ≠ 0 → ∀ i : ℕ, v (y ^ i) = (i : ℤ) * v y)
    (vm : ∀ y w : K, y ≠ 0 → w ≠ 0 → v (y * w) = v y + v w)
    (x q : K) (hq : q ≠ 0) (n D : ℕ) (B : ℤ) (hB : 0 ≤ B) (hQ : v q < B)
    (c b : ℕ → K) (e : ℕ → ℕ)
    (he : ∀ i < n, e i ≤ D)
    (hc : ∀ i < n, P (c i * q ^ e i) 0)
    (root : x ^ n = ∑ i ∈ Finset.range n, c i * x ^ i)
    (hb : ∀ i < n, P (b i) 0)
    (t C : ℤ) (eqB : B = C * (t+1)) :
    P x (-(D : ℤ) * B) ∧
    P (∑ i ∈ Finset.range n, b i * x ^ i) (-((n : ℤ) * D * C) * (t+1)) := by
  obtain ⟨hx,hy⟩ := Q473Plus.S08.conditional2117 P v zero ord add mul pow vp vm x q hq n D B hB hQ c b e he hc root hb
  refine ⟨hx, ?_⟩
  rw [show -((n : ℤ) * D * C) * (t+1) = (n : ℤ) * (-(D : ℤ) * B) by rw [eqB]; ring]
  exact hy

theorem s08_2128_2138 {X : Type*} (s : ℕ) (hs : 0 < s)
    (C : ℕ → X → X → Prop) (R H : ℕ → X → Prop)
    (bounded lambdaUpper exactMap : X → Prop) (F : X → X) (a : X)
    (refl : ∀ k x, C k x x)
    (trans : ∀ k x y z, C k x y → C k y z → C k x z)
    (weak : ∀ k j x y, k ≤ j → C j x y → C k x y)
    (complete : ∀ u : ℕ → X, (∀ k m n, k ≤ m → m ≤ n → C k (u m) (u n)) →
      ∃ b, ∀ k, ∃ N, ∀ n, N ≤ n → C k (u n) b)
    (initR : R (10*s) a) (initH : H (4*s) a)
    (initB : bounded a) (initL : lambdaUpper a)
    (corr : ∀ r x, 10*s ≤ r → R r x → C (r-s) x (F x))
    (linear : ∀ k x y, C (k+s) x y → H k x → H k y)
    (expand : ∀ r x, 10*s ≤ r → H (4*s) x → R r x →
      R (min (r+4*s) (2*r-2*s)) (F x))
    (down : ∀ k j x, k ≤ j → R j x → R k x)
    (stableB : ∀ x y, C (9*s) x y → bounded x → bounded y)
    (stableL : ∀ x y, C (9*s) x y → lambdaUpper x → lambdaUpper y)
    (cont : ∀ k x y, C (k+s) x y → R (k+s) x → R k y)
    (sep : ∀ y, (∀ k, R k y) → exactMap y)
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (D : ℕ → Submodule O M) (br : M →ₗ[O] M →ₗ[O] M)
    (closed : ∀ i x y, x ∈ D i → y ∈ D i → br x y ∈ D (i+1))
    (p d : O) (hd : d * 2 = p) (e f g : X → M)
    (rel : ∀ b, exactMap b → br (g b) (e b) = (2 : O) • e b ∧
      br (f b) (g b) = (2 : O) • f b ∧ br (e b) (f b) = g b)
    (c t : ℕ) (cost : s ≤ c * (t+1))
    (den : ∀ b, bounded b → p^s • e b ∈ D 0 ∧ p^s • f b ∈ D 0 ∧ p^s • g b ∈ D 0)
    (small : M → Prop) (det : ∀ b, lambdaUpper b → small (e b) ∨ small (f b) ∨ small (g b))
    (bound : ℕ → ℕ → Prop)
    (descend : ∀ i j x, p^j • x ∈ D i → small x → bound i (j+s))
    (mono : ∀ i m n, m ≤ n → bound i m → bound i n) :
    ∃ u : ℕ → X, ∃ b, u 0 = a ∧ (∀ n, u (n+1) = F (u n)) ∧
      (∀ n, H (4*s) (u n) ∧ R (10*s+n) (u n)) ∧
      (∀ k, ∃ N, ∀ n, N ≤ n → C k (u n) b) ∧
      exactMap b ∧ bounded b ∧ lambdaUpper b ∧
      ∀ h : ℕ, (∃ j : ℕ, j ≤ 2^h * (s+1) - 1 ∧ p^j • e b ∈ D h ∧
        p^j • f b ∈ D h ∧ p^j • g b ∈ D h ∧ bound h (j+s)) ∧
        bound h ((2*c+1) * 2^h * (t+1)) := by
  obtain ⟨u,b,h0,step,inv,lim,ex,bd,lu⟩ :=
    Q473.Homotopy2128.iterate_limit s hs C R H bounded lambdaUpper exactMap F a
      refl trans weak complete initR initH initB initL corr linear expand down stableB stableL cont sep
  obtain ⟨he,hf,hg⟩ := rel b ex
  obtain ⟨de,df,dg⟩ := den b bd
  exact ⟨u,b,h0,step,inv,lim,ex,bd,lu,fun h =>
    Q473.S08_2138.conditional D br closed p d hd (e b) (f b) (g b) he hf hg
      s c t cost de df dg small (det b lu) bound descend mono h⟩


theorem select_branch {W : Type*} (v A : ℤ) (c d t : ℕ)
    (valid : W → ℕ → Prop)
    (high : 20*A*c*(t+1) ≤ v → ∃ w s, 1 ≤ s ∧ s ≤ c*(t+1) ∧ valid w s)
    (low : v < 20*A*c*(t+1) → ∃ w s, 1 ≤ s ∧ s ≤ d*(t+1) ∧ valid w s) :
    ∃ w s, 1 ≤ s ∧ s ≤ max c d * (t+1) ∧ valid w s := by
  rcases le_or_gt (20*A*c*(t+1)) v with h | h
  · obtain ⟨w,s,hs,hc,hw⟩ := high h
    exact ⟨w,s,hs,hc.trans (Nat.mul_le_mul_right _ (le_max_left c d)),hw⟩
  · obtain ⟨w,s,hs,hd,hw⟩ := low h
    exact ⟨w,s,hs,hd.trans (Nat.mul_le_mul_right _ (le_max_right c d)),hw⟩

end Q473.ComposeGrowth
