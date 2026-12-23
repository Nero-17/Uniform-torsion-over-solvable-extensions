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


namespace Q473.Sandwich18031
section

variable {X : Type*} [AddCommGroup X] (W : AddSubgroup X)
variable (ℓ n : ℕ) (kill : ∀ w ∈ W, ℓ ^ n • w = (0 : X))

def timesPower : X →+ X where
  toFun x := ℓ ^ n • x
  map_zero' := smul_zero _
  map_add' x y := smul_add _ x y

def back (h : ∀ w ∈ W, ℓ ^ n • w = (0 : X)) : X ⧸ W →+ X :=
  QuotientAddGroup.lift W (timesPower ℓ n) (fun w hw => h w hw)

def induced (σ : X →+ X) (stable : ∀ w ∈ W, σ w ∈ W) : X ⧸ W →+ X ⧸ W :=
  QuotientAddGroup.lift W ((QuotientAddGroup.mk' W).comp σ)
    (fun w hw => (QuotientAddGroup.eq_zero_iff (σ w)).mpr (stable w hw))

theorem quotient_data :
    (QuotientAddGroup.mk' W).ker = W ∧
    Function.Surjective (QuotientAddGroup.mk' W) ∧
    (∀ x : X, back W ℓ n kill (QuotientAddGroup.mk' W x) = ℓ ^ n • x) ∧
    (∀ y : X ⧸ W, QuotientAddGroup.mk' W (back W ℓ n kill y) = ℓ ^ n • y) ∧
    (∀ σ : X →+ X, ∀ stable : ∀ w ∈ W, σ w ∈ W,
      (∀ x : X, induced W σ stable (QuotientAddGroup.mk' W x) =
        QuotientAddGroup.mk' W (σ x)) ∧
      (∀ y : X ⧸ W, back W ℓ n kill (induced W σ stable y) =
        σ (back W ℓ n kill y))) := by
  refine ⟨?_, QuotientAddGroup.mk'_surjective W, fun x => rfl, ?_, ?_⟩
  · ext x
    exact QuotientAddGroup.eq_zero_iff x
  · intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective W y
    exact map_nsmul (QuotientAddGroup.mk' W) (ℓ ^ n) x
  · intro σ stable
    refine ⟨fun x => rfl, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective W y
    exact (map_nsmul σ (ℓ ^ n) x).symm

end
section


variable (ℓ : ℕ) (X : Type*) [AddCommGroup X]

def compatible : AddSubgroup (ℕ → X) where
  carrier := {x | x 0 = 0 ∧ ∀ j : ℕ, ℓ • x (j+1) = x j}
  zero_mem' := ⟨rfl, fun _ => smul_zero ℓ⟩
  add_mem' := by
    intro x y hx hy
    constructor
    · change x 0 + y 0 = 0
      rw [hx.1, hy.1, add_zero]
    · intro j
      change ℓ • (x (j+1) + y (j+1)) = x j + y j
      rw [smul_add, hx.2 j, hy.2 j]
  neg_mem' := by
    intro x hx
    constructor
    · change -x 0 = 0
      rw [hx.1, neg_zero]
    · intro j
      change ℓ • (-x (j+1)) = -x j
      rw [smul_neg, hx.2 j]

variable {X} {Y Z : Type*} [AddCommGroup Y] [AddCommGroup Z]

def project (j : ℕ) : ↥(compatible ℓ X) →+ X where
  toFun x := x.val j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem torsion (x : ↥(compatible ℓ X)) (j : ℕ) :
    (ℓ ^ j) • project ℓ j x = 0 := by
  change (ℓ ^ j) • x.val j = 0
  induction j with
  | zero => rw [pow_zero, one_smul, x.property.1]
  | succ j ih => rw [pow_succ, mul_smul, x.property.2 j, ih]

def T (u : X →+ Y) : ↥(compatible ℓ X) →+ ↥(compatible ℓ Y) where
  toFun x := ⟨fun j => u (x.val j), by
    constructor
    · change u (x.val 0) = 0
      rw [x.property.1, map_zero]
    · intro j
      change ℓ • u (x.val (j+1)) = u (x.val j)
      rw [← map_nsmul, x.property.2 j]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero u)
  map_add' x y := Subtype.ext (funext fun j => map_add u (x.val j) (y.val j))

theorem naturality (u : X →+ Y) (j : ℕ) :
    (project ℓ j).comp (T ℓ u) = u.comp (project ℓ j) := by
  apply AddMonoidHom.ext
  intro x
  rfl

theorem composition (u : X →+ Y) (v : Y →+ Z) :
    T ℓ (v.comp u) = (T ℓ v).comp (T ℓ u) := by
  apply AddMonoidHom.ext
  intro x
  rfl

end
section

variable (p : ℕ) (T : Type*) [AddCommGroup T]
def tower1735 : AddSubgroup (ℕ → T) where
  carrier := {t | (∀ n, p ^ n • t n = 0) ∧
    ∀ m n : ℕ, m ≤ n → p ^ (n - m) • t n = t m}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun n => by simp [smul_add, hx.1 n, hy.1 n],
      fun m n h => by simp [smul_add, hx.2 m n h, hy.2 m n h]⟩
  neg_mem' := by
    intro x hx
    exact ⟨fun n => by simp [hx.1 n], fun m n h => by simp [hx.2 m n h]⟩

variable {T}

def lattice (n : ℕ) (W : AddSubgroup T) : AddSubgroup (ℕ → T) where
  carrier := {t | t ∈ tower1735 p T ∧ t n ∈ W}
  zero_mem' := ⟨(tower1735 p T).zero_mem, W.zero_mem⟩
  add_mem' := fun hx hy => ⟨(tower1735 p T).add_mem hx.1 hy.1, W.add_mem hx.2 hy.2⟩
  neg_mem' := fun hx => ⟨(tower1735 p T).neg_mem hx.1, W.neg_mem hx.2⟩

theorem lift_coordinate (onto : Function.Surjective (fun x : T => p • x))
    (n : ℕ) (x : T) (hx : p^n • x = 0) :
    ∃ t ∈ tower1735 p T, t n = x := by
  classical
  have roots : ∀ y : T, ∃ z : T, p • z = y := onto
  choose root hr using roots
  let u : ℕ → T := Nat.rec (motive := fun _ => T) x (fun _ y => root y)
  have stepU (k : ℕ) : p • u (k+1) = u k := hr (u k)
  let t := fun m : ℕ => p^(n-m) • u (m-n)
  have step (m : ℕ) : p • t (m+1) = t m := by
    dsimp only [t]
    by_cases h : m < n
    · rw [show m+1-n = 0 by omega, show m-n = 0 by omega,
        show n-m = n-(m+1)+1 by omega, pow_succ', mul_smul]
    · rw [show n-(m+1) = 0 by omega, show n-m = 0 by omega,
        show m+1-n = m-n+1 by omega, pow_zero, one_smul, one_smul, stepU]
  have compat (a b : ℕ) (hab : a ≤ b) : p^(b-a) • t b = t a := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      rw [show b+1-a = b-a+1 by omega, pow_succ, mul_smul, step, ih]
  have tn : t n = x := by simp [t, u]
  refine ⟨t, ⟨?_, compat⟩, tn⟩
  intro k
  have h0 := compat 0 k (Nat.zero_le k)
  have h1 := compat 0 n (Nat.zero_le n)
  rw [Nat.sub_zero] at h0
  rw [Nat.sub_zero, tn, hx] at h1
  exact h0.trans h1.symm

end

variable {X : Type*} [AddCommGroup X] (p n : ℕ) (W : AddSubgroup X)
    (kill : ∀ w ∈ W, p ^ n • w = (0 : X))

theorem back_image :
    (T p (back W p n kill)).range = W.comap (project p n) := by
  ext t
  constructor
  · rintro ⟨y,rfl⟩
    change back W p n kill (project p n y) ∈ W
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact ((quotient_data W p n kill).2.2.2.1 _).trans (torsion p y n)
  · intro ht
    let q := QuotientAddGroup.mk' W
    let y : compatible p (X ⧸ W) := ⟨fun k => q (t.val (k+n)), by
      constructor
      · change q (t.val (0+n)) = 0
        rw [Nat.zero_add]
        exact (QuotientAddGroup.eq_zero_iff _).mpr ht
      · intro k
        change p • q (t.val (k+1+n)) = q (t.val (k+n))
        rw [← map_nsmul, Nat.add_right_comm k 1 n, t.property.2]⟩
    refine ⟨y, Subtype.ext ?_⟩
    funext k
    change p ^ n • t.val (k+n) = t.val k
    suffices h : ∀ m : ℕ, p ^ m • t.val (k+m) = t.val k from h n
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, Nat.add_succ, t.property.2, ih]

theorem sandwich {G : Type*} [Group G] (σ : G → (X ≃+ X))
    (stable : ∀ g : G, ∀ w ∈ W, σ g w ∈ W)
    (onto : Function.Surjective (fun x : X => p • x))
    (α : X →+ X ⧸ W)
    (equiv : ∀ g : G, ∀ x, α (σ g x) =
      induced W (σ g).toAddMonoidHom (stable g) (α x))
    (C : ℕ) (_hC : 0 < C)
    (coker : ∀ z : ↥(compatible p (X ⧸ W)) ⧸ (T p α).range,
      p ^ Nat.log p C • z = 0) :
    let f := (back W p n kill).comp α
    let Λ := W.comap (project p n)
    let d := p ^ Nat.log p C
    (∀ g : G, ∀ x, f (σ g x) = σ g (f x)) ∧
    (∀ t : compatible p X, ∀ j, (T p f t).val j = f (t.val j)) ∧
    (∀ t ∈ Λ, d • t ∈ (T p f).range) ∧
    (T p f).range ≤ Λ ∧
    (fun x : X => d • x) '' (W : Set X) ⊆ f '' {x : X | p^n • x = 0} ∧
    f '' {x : X | p^n • x = 0} ⊆ (W : Set X) := by
  intro f Λ d
  have outer : (T p f).range ≤ Λ := by
    rintro _ ⟨x,rfl⟩
    change T p f x ∈ W.comap (project p n)
    rw [← back_image p n W kill]
    exact ⟨T p α x, rfl⟩
  have inner : ∀ t ∈ Λ, d • t ∈ (T p f).range := by
    intro t ht
    change t ∈ W.comap (project p n) at ht
    rw [← back_image p n W kill] at ht
    obtain ⟨y,rfl⟩ := ht
    have hy := coker (QuotientAddGroup.mk' (T p α).range y)
    rw [← map_nsmul] at hy
    obtain ⟨x,hx⟩ : d • y ∈ (T p α).range :=
      (QuotientAddGroup.eq_zero_iff _).mp hy
    refine ⟨x, ?_⟩
    change T p (back W p n kill) (T p α x) = _
    rw [hx, map_nsmul]
  have liftX (x : X) (hx : p^n • x = 0) :
      ∃ t : compatible p X, project p n t = x := by
    obtain ⟨t,ht,he⟩ := lift_coordinate p onto n x hx
    refine ⟨⟨t, ?_⟩, he⟩
    constructor
    · simpa using ht.1 0
    · intro j
      simpa using ht.2 j (j+1) (Nat.le_succ j)
  refine ⟨?_, fun _ _ => rfl, inner, outer, ?_, ?_⟩
  · intro g x
    change back W p n kill (α (σ g x)) = _
    rw [equiv]
    exact ((quotient_data W p n kill).2.2.2.2 (σ g).toAddMonoidHom (stable g)).2 (α x)
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨t,ht⟩ := liftX w (kill w hw)
    have ht' : t ∈ Λ := show project p n t ∈ W by rwa [ht]
    obtain ⟨x,hx⟩ := inner t ht'
    refine ⟨project p n x, torsion p x n, ?_⟩
    change project p n (T p f x) = d • w
    rw [hx, map_nsmul, ht]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht⟩ := liftX x hx
    rw [← ht]
    exact outer (show T p f t ∈ (T p f).range from ⟨t,rfl⟩)

end Q473.Sandwich18031

namespace Q473.Sandwich18031

theorem quotient_transport {X Y G : Type*} [AddCommGroup X] [AddCommGroup Y] [Group G]
    (σ : G → (X ≃+ X)) (τ : G → (Y ≃+ Y))
    (p : ℕ) [Fact p.Prime] (n : ℕ) (_hn : 1 ≤ n)
    (onto : Function.Surjective (fun x : X => p • x))
    (q : X →+ Y) (hq : Function.Surjective q)
    (kill : ∀ w ∈ q.ker, p ^ n • w = (0 : X))
    (g : Y →+ X) (hg : ∀ x, g (q x) = p ^ n • x)
    (α : X →+ Y) [Finite α.ker] (ha : Function.Surjective α)
    (eqQ : ∀ s x, q (σ s x) = τ s (q x))
    (eqA : ∀ s x, α (σ s x) = τ s (α x))
    (D C : ℕ) (hD : D = Nat.card α.ker) (hpos : 0 < D) (hC : D ≤ C) :
    ∃ stable : ∀ s : G, ∀ w ∈ q.ker, σ s w ∈ q.ker,
    ∃ E : X ⧸ q.ker ≃+ Y,
    let a := E.symm.toAddMonoidHom.comp α
    let f := g.comp α
    let Λ := q.ker.comap (project p n)
    let d := p ^ Nat.log p C
    (∀ x, E (QuotientAddGroup.mk' q.ker x) = q x) ∧
    (∀ s z, E (induced q.ker (σ s).toAddMonoidHom (stable s) z) = τ s (E z)) ∧
    g.comp E.toAddMonoidHom = back q.ker p n kill ∧
    (∀ s x, a (σ s x) = induced q.ker (σ s).toAddMonoidHom (stable s) (a x)) ∧
    a.ker = α.ker ∧
    (∀ s x, f (σ s x) = σ s (f x)) ∧
    (∀ t : compatible p X, ∀ j, (T p f t).val j = f (t.val j)) ∧
    (∀ t ∈ Λ, d • t ∈ (T p f).range) ∧
    (T p f).range ≤ Λ ∧
    (fun x : X => d • x) '' (q.ker : Set X) ⊆ f '' {x : X | p^n • x = 0} ∧
    f '' {x : X | p^n • x = 0} ⊆ (q.ker : Set X) := by
  have stable : ∀ s : G, ∀ w ∈ q.ker, σ s w ∈ q.ker := by
    intro s w hw
    change q w = 0 at hw
    change q (σ s w) = 0
    rw [eqQ, hw, map_zero]
  let E := QuotientAddGroup.quotientKerEquivOfSurjective q hq
  have mk (x : X) : E (QuotientAddGroup.mk' q.ker x) = q x := rfl
  have eqE (s : G) (z : X ⧸ q.ker) :
      E (induced q.ker (σ s).toAddMonoidHom (stable s) z) = τ s (E z) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective q.ker z
    exact eqQ s x
  have gb : g.comp E.toAddMonoidHom = back q.ker p n kill := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective q.ker z
    exact hg x
  let a := E.symm.toAddMonoidHom.comp α
  have Ea (x : X) : E (a x) = α x := E.apply_symm_apply _
  have ea (s : G) (x : X) :
      a (σ s x) = induced q.ker (σ s).toAddMonoidHom (stable s) (a x) := by
    apply E.injective
    rw [Ea, eqE, Ea, eqA]
  have ker : a.ker = α.ker := by
    ext x
    change a x = 0 ↔ α x = 0
    rw [← E.injective.eq_iff, Ea, map_zero]
  refine ⟨stable, E, mk, eqE, gb, ea, ker, ?_⟩
  have sur : Function.Surjective a := E.symm.surjective.comp ha
  letI : Finite a.ker := by rw [ker]; infer_instance
  have card : D = Nat.card a.ker := by rw [ker, hD]
  have coker := (Q473.Boundary18030.coker_card p a sur onto D C card hpos hC).2
  have hs := sandwich p n q.ker kill σ stable onto a ea C (lt_of_lt_of_le hpos hC) coker
  have same : (back q.ker p n kill).comp a = g.comp α := by
    rw [← gb]
    apply AddMonoidHom.ext
    intro x
    exact congrArg g (Ea x)
  dsimp only at hs
  rw [same] at hs
  exact hs

end Q473.Sandwich18031
