import Mathlib

namespace Q473.Primary184d
variable {A : Type*} [AddCommGroup A]

def killed (A : Type*) [AddCommGroup A] (P : ℕ → Prop) (one : P 1)
    (mul : ∀ {a b}, P a → P b → P (a * b)) : AddSubgroup A where
  carrier := {x | ∃ n : ℕ, P n ∧ n • x = 0}
  zero_mem' := ⟨1, one, smul_zero _⟩
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_neg, hx, neg_zero]⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, mul ha hb, ?_⟩
    rw [smul_add, mul_smul a b x, smul_comm a b x, hx, smul_zero, zero_add,
      mul_smul a b y, hy, smul_zero]

def primary (A : Type*) [AddCommGroup A] (p : ℕ) :=
  killed A (fun n => ∃ k : ℕ, n = p ^ k) ⟨0, (pow_zero p).symm⟩ (by
    rintro a b ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i+j, (pow_add p i j).symm⟩)

def away (A : Type*) [AddCommGroup A] (p : ℕ) :=
  killed A (Nat.Coprime p) (by simp) (fun ha hb => Nat.Coprime.mul_right ha hb)

private theorem splitPoint (p : ℕ) (hp : p.Prime) (x : A) (hx : addOrderOf x ≠ 0) :
    ∃ y : primary A p, x - (y : A) ∈ away A p := by
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hm
  let a := p ^ k
  have hax : a • (m • x) = 0 := by
    rw [← mul_smul, show a * m = addOrderOf x from he.symm, addOrderOf_nsmul_eq_zero]
  have hmx : m • (a • x) = 0 := by rw [smul_comm, hax]
  have hbez := Nat.gcd_eq_gcd_ab a m
  rw [(Nat.Coprime.pow_left k hc).gcd_eq_one, Nat.cast_one] at hbez
  have hsum := congrArg (fun z : ℤ => z • x) hbez
  change (1 : ℤ) • x = _ at hsum
  rw [one_smul, add_smul, mul_comm (a : ℤ), mul_comm (m : ℤ), mul_smul, mul_smul,
    natCast_zsmul, natCast_zsmul] at hsum
  refine ⟨⟨Nat.gcdB a m • (m • x), a, ⟨k, rfl⟩, ?_⟩, ?_⟩
  · rw [smul_comm, hax, smul_zero]
  · refine ⟨m, hc, ?_⟩
    change m • (x - Nat.gcdB a m • (m • x)) = 0
    rw [sub_eq_of_eq_add hsum, smul_comm, hmx, smul_zero]

private theorem zero_of_order_one {x : A} (h : addOrderOf x = 1) : x = 0 := by
  have hx := addOrderOf_nsmul_eq_zero x
  rwa [h, one_smul] at hx

private theorem uniq (p : ℕ) {x : A} (y z : primary A p)
    (hy : x - (y : A) ∈ away A p) (hz : x - (z : A) ∈ away A p) : y = z := by
  have hv : (y : A) - z ∈ away A p := by
    convert (away A p).sub_mem hz hy using 1
    abel
  obtain ⟨m,hm,hv'⟩ := hv
  obtain ⟨n,⟨k,rfl⟩,hu⟩ := (primary A p).sub_mem y.property z.property
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hv')
  rw [(Nat.Coprime.pow_left k hm).gcd_eq_one] at hd
  exact Subtype.ext (sub_eq_zero.mp (zero_of_order_one (Nat.dvd_one.mp hd)))

theorem primaryEmbedding (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (ht : ∀ x : A, addOrderOf x ≠ 0)
    (supp : ∀ x : A, ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ∈ S) :
    ∃ f : A →+ ((p : S) → primary A p.val), Function.Injective f := by
  choose g hg using fun (p : S) (x : A) => splitPoint p.val (hs _ p.property) x (ht x)
  let f : A →+ ((p : S) → primary A p.val) :=
    { toFun := fun x p => g p x
      map_zero' := by
        funext p
        exact uniq p.val (g p 0) 0 (hg p 0) (by simp)
      map_add' := by
        intro x y
        funext p
        apply uniq p.val (g p (x+y)) (g p x + g p y) (hg p (x+y))
        change x + y - ((g p x : A) + (g p y : A)) ∈ away A p.val
        convert (away A p.val).add_mem (hg p x) (hg p y) using 1
        abel }
  refine ⟨f, ?_⟩
  intro x y h
  apply sub_eq_zero.mp
  apply zero_of_order_one
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  let i : S := ⟨p, supp _ p hp hd⟩
  have he : g i (x-y) = 0 := congrFun (show f (x-y) = 0 by rw [map_sub,h,sub_self]) i
  have hv := hg i (x-y)
  rw [he] at hv
  change x - y - (0 : A) ∈ away A p at hv
  rw [sub_zero] at hv
  obtain ⟨m,hm,hz⟩ := hv
  exact hp.coprime_iff_not_dvd.mp hm (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz))

end Q473.Primary184d
