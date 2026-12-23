import Mathlib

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
