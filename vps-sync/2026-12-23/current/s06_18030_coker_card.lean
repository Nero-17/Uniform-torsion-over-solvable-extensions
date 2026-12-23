import Mathlib

namespace Q473.Boundary18030
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

def T (p : ℕ) (X : Type*) [AddCommGroup X] : AddSubgroup (ℕ → X) where
  carrier := {x | x 0 = 0 ∧ ∀ j, p • x (j+1) = x j}
  zero_mem' := ⟨rfl, fun j => smul_zero p⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by simp [hx.1, hy.1], fun j => by simp [smul_add, hx.2 j, hy.2 j]⟩
  neg_mem' := by
    intro x hx
    exact ⟨by simp [hx.1], fun j => by simp [hx.2 j]⟩

variable {p a m : ℕ}

lemma shift (x : ℕ → X) (h : ∀ j, p • x (j+1) = x j) (j b : ℕ) :
    p^b • x (j+b) = x j := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ, mul_smul, ← Nat.add_assoc, h, ih]

lemma killed (x : T p X) (j : ℕ) : p^j • x.val j = 0 := by
  simpa only [zero_add, x.property.1] using shift x.val x.property.2 0 j

def induced (p : ℕ) (f : X →+ Y) : T p X →+ T p Y where
  toFun x := ⟨fun j => f (x.val j), by
    refine ⟨?_, fun j => ?_⟩
    · change f (x.val 0) = 0
      rw [x.property.1, map_zero]
    · change p • f (x.val (j+1)) = f (x.val j)
      rw [← map_nsmul, x.property.2]⟩
  map_zero' := by apply Subtype.ext; funext j; exact map_zero f
  map_add' := by intro x y; apply Subtype.ext; funext j; exact map_add f _ _

def boundary (p a : ℕ) (b : Y →+ X) : T p Y →+ X where
  toFun y := b (y.val a)
  map_zero' := map_zero b
  map_add' := fun _ _ => map_add b _ _

lemma inverse_aux (c : Nat.Coprime p m) (j : ℕ) (x : X) (hx : p^j • x = 0) :
    Nat.gcdB (p^j) m • (m • x) = x := by
  have e := Nat.gcd_eq_gcd_ab (p^j) m
  rw [(c.pow_left j).gcd_eq_one, Nat.cast_one] at e
  rw [mul_comm (↑(p^j) : ℤ), mul_comm (↑m : ℤ)] at e
  have h := congrArg (fun z : ℤ => z • x) e
  simp only [one_smul, add_smul, mul_smul, natCast_zsmul, hx, smul_zero, zero_add] at h
  exact h.symm

lemma divide (c : Nat.Coprime p m) (z : T p X) :
    ∃ x : T p X, ∀ j, m • x.val j = z.val j := by
  let u : ℕ → X := fun j => Nat.gcdB (p^j) m • z.val j
  have hu (j : ℕ) : m • u j = z.val j := by
    unfold u
    rw [smul_comm]
    exact inverse_aux c j _ (killed z j)
  have ku (j : ℕ) : p^j • u j = 0 := by
    unfold u
    rw [smul_comm, killed, smul_zero]
  refine ⟨⟨u, ?_, ?_⟩, hu⟩
  · simpa using ku 0
  intro j
  have h : p^j • (p • u (j+1)) = 0 := by rw [← mul_smul, ← pow_succ, ku]
  calc
    p • u (j+1) = _ := (inverse_aux c j _ h).symm
    _ = u j := by
      rw [smul_comm m p, hu, z.property.2, ← hu j]
      exact inverse_aux c j _ (ku j)

theorem result (f : X →+ Y) [Finite f.ker] (hf : Function.Surjective f)
    (hp : Function.Surjective (fun x : X => p • x))
    (hd : Nat.card f.ker = p^a * m) (c : Nat.Coprime p m) :
    ∃ b : Y →+ X, (∀ x, b (f x) = Nat.card f.ker • x) ∧
      (∀ x, x ∈ (boundary p a b).range ↔ ∃ k ∈ f.ker, m • k = x) ∧
      (boundary p a b).ker = (induced p f).range ∧
      Nonempty ((T p Y ⧸ (induced p f).range) ≃+ (boundary p a b).range) := by
  have hs : ∀ y, ∃ x, f x = y := hf
  choose r hr using hs
  let d := Nat.card f.ker
  have same (x z : X) (e : f x = f z) : d • x = d • z := by
    let k : f.ker := ⟨x-z, by change f (x-z) = 0; rw [map_sub, e, sub_self]⟩
    have h : d • k = 0 := card_nsmul_eq_zero'
    have t : d • (x-z) = 0 := congrArg Subtype.val h
    exact sub_eq_zero.mp (by rw [← smul_sub]; exact t)
  let b : Y →+ X := {
    toFun := fun y => d • r y
    map_zero' := (same (r 0) 0 (by rw [hr, map_zero])).trans (smul_zero _)
    map_add' := fun y z => (same (r (y+z)) (r y+r z)
      (by rw [hr, map_add, hr, hr])).trans (smul_add _ _ _) }
  have hb (x : X) : b (f x) = Nat.card f.ker • x := same _ x (hr _)
  have hb' (y : Y) : f (b y) = Nat.card f.ker • y := by
    obtain ⟨x, rfl⟩ := hf y
    rw [hb, map_nsmul]
  have hk : (boundary p a b).ker = (induced p f).range := by
    apply AddSubgroup.ext
    intro y
    change b (y.val a) = 0 ↔ ∃ x : T p X, induced p f x = y
    constructor
    · intro hy
      let z : T p X := ⟨fun j => b (y.val (j+a)), by
        refine ⟨by simpa only [zero_add] using hy, fun j => ?_⟩
        change p • b (y.val (j+1+a)) = b (y.val (j+a))
        rw [show j+1+a = j+a+1 by omega, ← map_nsmul, y.property.2]⟩
      obtain ⟨x, hx⟩ := divide c z
      refine ⟨x, ?_⟩
      apply Subtype.ext
      funext j
      change f (x.val j) = y.val j
      have h : m • f (x.val j) = m • y.val j := by
        rw [← map_nsmul, hx]
        change f (b (y.val (j+a))) = _
        rw [hb', hd, mul_comm, mul_smul, shift y.val y.property.2]
      exact (inverse_aux c j _ (show p^j • f (x.val j) = 0 by
        rw [← map_nsmul, killed, map_zero])).symm.trans
          (by rw [h]; exact inverse_aux c j _ (killed y j))
    · rintro ⟨x, rfl⟩
      change b (f (x.val a)) = 0
      rw [hb, hd, mul_comm, mul_smul, killed, smul_zero]
  refine ⟨b, hb, ?_, hk, ?_⟩
  · intro x
    change (∃ y : T p Y, b (y.val a) = x) ↔ _
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨u, hu⟩ := hf (y.val a)
      refine ⟨p^a • u, ?_, ?_⟩
      · change f (p^a • u) = 0
        rw [map_nsmul, hu, killed]
      · rw [← hu, hb, hd, mul_comm, mul_smul]
    · rintro ⟨k, hk0, rfl⟩
      choose root hroot using hp
      let u : ℕ → X := Nat.rec k (fun _ t => root t)
      have h (j : ℕ) : p • u (j+1) = u j := hroot (u j)
      let y : T p Y := ⟨fun j => f (u j), hk0, fun j => by rw [← map_nsmul, h]⟩
      refine ⟨y, ?_⟩
      change b (f (u a)) = _
      have e : p^a • u a = k := by
        have hu : u 0 = k := rfl
        simpa only [zero_add, hu] using shift u h 0 a
      rw [hb, hd, mul_comm, mul_smul, e]
  · rw [← hk]
    exact ⟨QuotientAddGroup.quotientKerEquivRange _⟩

end Q473.Boundary18030

namespace Q473.Primary18030

private theorem primaryMul (G : Type*) [CommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    let q := p ^ (Nat.card G).factorization p
    let m := Nat.card G / q
    Set.range (fun x : G => x ^ m) = {x : G | x ^ q = 1} ∧
      Nat.card (Set.range (fun x : G => x ^ m)) = q := by
  let P : Sylow p G := Classical.arbitrary _
  let q := p ^ (Nat.card G).factorization p
  let m := Nat.card G / q
  have hq : Nat.card P = q := P.card_eq_multiplicity
  have hm : m = P.index := by
    change Nat.card G / q = P.index
    rw [← hq, ← P.1.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
  have cop : m.Coprime q := by
    rw [hm, ← hq]
    exact P.card_coprime_index.symm
  have sub : Set.range (fun x : G => x ^ m) ⊆ (P.1 : Set G) := by
    rintro _ ⟨x, rfl⟩
    rw [hm]
    exact P.1.pow_index_mem x
  have kill : (P.1 : Set G) ⊆ {x : G | x ^ q = 1} := by
    intro x hx
    change x ^ q = 1
    rw [← hq]
    exact congrArg (fun t : P => (t : G))
      (pow_card_eq_one' (x := (⟨x, hx⟩ : P)))
  have back : {x : G | x ^ q = 1} ⊆ Set.range (fun x : G => x ^ m) := by
    intro x hx
    have h : orderOf x ∣ q := orderOf_dvd_of_pow_eq_one hx
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (cop.of_dvd_right h)
    refine ⟨x ^ k, ?_⟩
    change (x ^ k) ^ m = x
    rw [← pow_mul, Nat.mul_comm k m, pow_mul]
    exact hk
  have eq := Set.Subset.antisymm sub (kill.trans back)
  exact ⟨Set.Subset.antisymm (sub.trans kill) back, (congrArg (fun S : Set G => Nat.card S) eq).trans hq⟩

theorem primaryCard (H : Type*) [AddCommGroup H] [Finite H]
    (p : ℕ) [Fact p.Prime] :
    let a := (Nat.card H).factorization p
    let m := Nat.card H / p ^ a
    Set.range (fun x : H => m • x) = {x : H | (p ^ a) • x = 0} ∧
      Nat.card (Set.range (fun x : H => m • x)) = p ^ a := by
  exact primaryMul (Multiplicative H) p

end Q473.Primary18030

namespace Q473.Boundary18030

theorem coker_card {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (p : ℕ) [Fact p.Prime] (f : X →+ Y) [Finite f.ker]
    (hf : Function.Surjective f) (hp : Function.Surjective (fun x : X => p • x))
    (D C : ℕ) (hD : D = Nat.card f.ker) (hpos : 0 < D) (hC : D ≤ C) :
    Nat.card (T p Y ⧸ (induced p f).range) = p ^ ((Nat.card f.ker).factorization p) ∧
      ∀ z : T p Y ⧸ (induced p f).range, p ^ (Nat.log p C) • z = 0 := by
  subst D
  let a := (Nat.card f.ker).factorization p
  let m := Nat.card f.ker / p ^ a
  have hprime : p.Prime := Fact.out
  have hd : Nat.card f.ker = p ^ a * m :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card f.ker) p)).symm
  have hc : Nat.Coprime p m := Nat.coprime_ordCompl hprime hpos.ne'
  obtain ⟨b, _, hr, _, ⟨e⟩⟩ := result (p := p) (a := a) (m := m) f hf hp hd hc
  let A := Set.range (fun x : f.ker => m • x)
  let j : A → (boundary p a b).range := fun x =>
    ⟨x.val.val, (hr _).mpr (by
      obtain ⟨k, hk⟩ := x.property
      exact ⟨k.val, k.property, congrArg Subtype.val hk⟩)⟩
  have bij : Function.Bijective j := by
    constructor
    · intro x y h
      have hv := congrArg (fun z : (boundary p a b).range => z.val) h
      exact Subtype.ext (Subtype.ext hv)
    · intro y
      obtain ⟨k, hk, he⟩ := (hr y.val).mp y.property
      let t : f.ker := ⟨k, hk⟩
      exact ⟨⟨m • t, ⟨t, rfl⟩⟩, Subtype.ext he⟩
  have cardA : Nat.card A = p ^ a := (Q473.Primary18030.primaryCard f.ker p).2
  have cardQ : Nat.card (T p Y ⧸ (induced p f).range) = p ^ a :=
    (Nat.card_congr e.toEquiv).trans
      ((Nat.card_congr (Equiv.ofBijective j bij)).symm.trans cardA)
  refine ⟨cardQ, ?_⟩
  intro z
  have ha : a ≤ Nat.log p C := Nat.le_log_of_pow_le hprime.one_lt
    ((Nat.le_of_dvd hpos (Nat.ordProj_dvd (Nat.card f.ker) p)).trans hC)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ha
  rw [hn, pow_add, mul_comm, mul_smul, ← cardQ, card_nsmul_eq_zero', smul_zero]

end Q473.Boundary18030
