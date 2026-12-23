import Q473Plus.Surface.Sextic

namespace Q473Plus.Surface
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem s03_839_fixed_readout (hp5 : 5 ≤ p) (hD : ¬ IsSquare (PadicInt.toZMod D))
    (x : QuadraticAlgebra ℤ_[p] D 0) (q a h L r : ℕ)
    (hq : 2 ≤ q) (hr : 4*L ≤ r)
    (hx : x.norm = 1) (ho : orderOf x = 2^q-1)
    (red : orderOf (quadReduce D x) = 2^q-1) (hn : x^(p+1) = 1) :
    let t := x^(2^h)
    let v := 1 + star (x^(2^a))
    let f := readout (t*v).re (t*v).im
    let P := surfaceProduct D ((p : ℤ_[p])^L) 1 t.re t.im v.re v.im
    let I := Ideal.span {(p : ℤ_[p])^L}
    let J := Ideal.span {(p : ℤ_[p])^(if h ≡ a [MOD q] then 2*L else L)}
    P.map f = Submodule.prod I J ∧ P = (Submodule.prod I J).comap f ∧
      (P.toAddSubgroup.map (fourScale p (r*2^h))).relIndex
        (surfaceP D ((p : ℤ_[p])^L) v.re v.im).toAddSubgroup =
        p^(4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0)) := by
  have odd : Odd (2^q-1 : ℕ) := by
    have pos : 0 < (2 : ℕ)^(q-1) := by positivity
    have e : (2 : ℕ)^q = 2^(q-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact ⟨2^(q-1)-1,by omega⟩
  have hp : 2 < p := by omega
  let z := x^(2^a)
  intro t v f P I J
  let y := x^(2^h) * star z
  have pow (n : ℕ) : (x^n)^(2^q-1) = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,← ho,pow_orderOf_eq_one,one_pow]
  have starPow : (star z)^(2^q-1) = 1 := by rw [← star_pow,pow,star_one]
  have hv : IsUnit v.norm := isUnit_iff_norm_isUnit.mp
    (by change IsUnit (1 + star z); rw [add_comm]; exact root_plus_unit hp odd _ starPow)
  have hy : y.norm = 1 := by
    unfold y z
    rw [map_mul,QuadraticAlgebra.norm_star,map_pow,map_pow,hx,one_pow,one_pow,one_mul]
  have ey : y^(2^q-1) = 1 := by rw [show y = x^(2^h)*star z from rfl,mul_pow,pow,starPow,one_mul]
  have hz : z * star z = 1 := by
    rw [← algebraMap_norm_eq_mul_star]
    simp [z,hx]
  have rel : x^(2^h)*v = y*star v := by
    change x^(2^h)*(1 + star z) = x^(2^h)*star z*star (1 + star z)
    rw [star_add,star_one,star_star,mul_assoc,mul_add (star z),mul_one,
      mul_comm (star z) z,hz,add_comm (star z)]
  have hit : y = 1 ↔ h ≡ a [MOD q] := by
    have hf := isOfFinOrder_iff_pow_eq_one.mpr
      (show ∃ n : ℕ, 0 < n ∧ x^n=1 from
        ⟨2^q-1,odd.pos,by rw [← ho,pow_orderOf_eq_one]⟩)
    rw [← mersenne_iff hq,← ho,← hf.pow_eq_pow_iff_modEq]
    constructor
    · intro e
      calc
        x^(2^h) = x^(2^h)*(star z*z) := by rw [mul_comm (star z),hz,mul_one]
        _ = z := by rw [← mul_assoc,show x^(2^h)*star z = 1 from e,one_mul]
    · intro e
      unfold y
      rw [e]
      exact hz
  let T := if h ≡ a [MOD q] then L else 0
  have hd : (p : ℤ_[p])^T ∣ y.im := by
    unfold T
    split
    · rename_i e
      rw [hit.mpr e,im_one]; exact dvd_zero _
    · simp
  have he : T = L ∨ y.im ∣ (p : ℤ_[p])^T := by
    unfold T
    split
    · exact Or.inl rfl
    · rename_i e
      exact Or.inr (quadRatioImUnit hp5 hD hq x red hn h a (fun f => e f.symm)).dvd
  have hu := root_real_unit hp odd y hy ey
  have hT : T ≤ L := by unfold T; split <;> omega
  have eqv : t*v*v = y * QuadraticAlgebra.C v.norm := by
    unfold t
    rw [rel,mul_assoc,mul_comm (star v),← algebraMap_norm_eq_mul_star,algebraMap_eq]
  let u := (t*v).re
  let z := (t*v).im
  have re : u*v.re+D*z*v.im = (y).re * v.norm := by
    have H := congrArg QuadraticAlgebra.re eqv
    simp at H
    unfold u z
    simp
    linear_combination H
  have im : -u*v.im-z*v.re = (y).im * (-v.norm) := by
    have H := congrArg QuadraticAlgebra.im eqv
    simp at H
    unfold u z
    simp
    linear_combination -H
  have hnq : t.norm = 1 := by unfold t; rw [map_pow,hx,one_pow]
  have hn' : t.re^2-D*t.im^2=1 := by simpa [norm_def,pow_two,mul_assoc] using hnq
  have hz : IsUnit (u^2-D*z^2) := by
    have H : IsUnit (t*v).norm := by rw [map_mul,hnq,one_mul]; exact hv
    simpa [u,z,norm_def,pow_two,mul_assoc] using H
  have eu : u = t.re*v.re+D*t.im*v.im := by simp [u] <;> ring
  have ez : z = t.im*v.re+t.re*v.im := by simp [z] <;> ring
  have hk : LinearMap.ker f ≤ P :=
    readout_kernel D ((p : ℤ_[p])^L) 1 t.re t.im v.re v.im u z hz eu ez
  have ht : (if h ≡ a [MOD q] then 2*L else L) = L+T := by
    unfold T
    split <;> omega
  have hm : P.map f = Submodule.prod I J := by
    unfold J
    rw [ht]
    apply readout_eq D ((p : ℤ_[p])^L) 1 t.re t.im v.re v.im u z
      ((p : ℤ_[p])^L) ((p : ℤ_[p])^(L+T)) hn' hz eu ez
    · rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
    · rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
    · exact dvd_mul_right _ _
    · rw [pow_add, im]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left hd _)
    · rw [mul_one]; exact dvd_mul_right _ _
    · right
      rw [mul_one, re]
      simpa using mul_dvd_mul (dvd_refl ((p : ℤ_[p])^L))
        ((hu.mul hv).dvd (a := 1))
    · rcases he with e | e
      · right
        rw [e, ← pow_mul, Nat.mul_two]
      · left
        rw [pow_add, im]
        exact mul_dvd_mul (dvd_refl _) (by
          simpa using mul_dvd_mul e (show -v.norm ∣ 1 from hv.neg.dvd))
  refine ⟨hm, ?_, sextic_exponent hp5 hD x q a h L r hq hr hx ho red hn odd⟩
  rw [← hm, Submodule.comap_map_eq, sup_eq_left.mpr hk]

end Q473Plus.Surface
