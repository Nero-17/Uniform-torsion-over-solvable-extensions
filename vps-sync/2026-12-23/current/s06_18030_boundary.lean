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
