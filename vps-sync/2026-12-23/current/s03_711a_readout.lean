import Q473Plus.Surface.Principal

namespace Q473Plus.Surface
open QuadraticAlgebra Q473Plus.Exact Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem s03_711a_readout (hp5 : 5 ≤ p) (hD : IsUnit D)
    (x : QuadraticAlgebra ℤ_[p] D 0)
    (rel : x * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = ⟨1,p⟩) (L h : ℕ) (hL : 2 ≤ L) (hh : 0 < h) :
    let v : QuadraticAlgebra ℤ_[p] D 0 := ⟨1,-p⟩
    let q := x^(2^h)
    let f := readout (q*v).re (q*v).im
    let P := surfaceProduct D ((p : ℤ_[p])^L) p q.re q.im 1 (-p)
    let I := Ideal.span { (p : ℤ_[p])^(L+1) }
    let J := Ideal.span { (p : ℤ_[p])^(correction p L h) }
    P.map f = Submodule.prod I J ∧ P = (Submodule.prod I J).comap f ∧
      ∀ a, a ∈ P ↔ (p : ℤ_[p])^(L+1) ∣ (f a).1 ∧
        (p : ℤ_[p])^(correction p L h) ∣ (f a).2 := by
  intro v q f P I J
  have hp : 2 < p := by omega
  obtain ⟨y,hy,ry,py⟩ := quad_principal_exists hp hD
  have unitV : IsUnit (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) := by
    rw [isUnit_iff_norm_isUnit,unit_residue]
    simp [norm_def]
  have same : y = x := by
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp unitV
    calc
      y = y * ((⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) * z) := by rw [hz, mul_one]
      _ = x * ((⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) * z) := by
        rw [← mul_assoc, ry, ← rel, mul_assoc]
      _ = x := by rw [hz, mul_one]
  rw [same] at hy py
  have hx := hy
  have principal := py

  have hv : IsUnit v.norm := by rw [unit_residue]; simp [v,norm_def]
  have rel' : x*v = star v := by
    change x * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = _
    rw [rel]
    apply QuadraticAlgebra.ext <;> simp [v]
  let n := 2^h-1
  have hpow : 1 < (2 : ℕ)^h := one_lt_pow₀ (by decide) hh.ne'
  have hn : n ≠ 0 := Nat.sub_ne_zero_of_lt hpow
  have e : x^(2^h)*v = x^n*star v := by
    rw [← rel',← mul_assoc,← pow_succ,show n+1 = 2^h by unfold n; omega]
  have hu : IsUnit (x^n).re := by
    obtain ⟨u,_,eu⟩ := principal
    exact principal_real x ⟨u,eu⟩ n
  obtain ⟨d₁,d₂⟩ := principal_imaginary hp x hx principal hn
  let T := min L (multiplicity p n+1)
  have hT : T ≤ L := min_le_left _ _
  have hc : 1 ≤ T := by unfold T; omega
  have d : (p : ℤ_[p])^T ∣ (x^n).im := (pow_dvd_pow _ (min_le_right _ _)).trans d₁
  have de : T=L ∨ (x^n).im ∣ (p : ℤ_[p])^T := by
    rcases le_total L (multiplicity p n+1) with a|a
    · exact Or.inl (min_eq_left a)
    · exact Or.inr (by unfold T; rw [min_eq_right a]; exact d₂)

  have eqv : q*v*v = x^n * QuadraticAlgebra.C v.norm := by
    unfold q
    rw [e,mul_assoc,mul_comm (star v),← algebraMap_norm_eq_mul_star,algebraMap_eq]
  let u := (q*v).re
  let z := (q*v).im
  have re : u*v.re+D*z*v.im = (x^n).re * v.norm := by
    have H := congrArg QuadraticAlgebra.re eqv
    simp at H
    unfold u z
    simp
    linear_combination H
  have im : -u*v.im-z*v.re = (x^n).im * (-v.norm) := by
    have H := congrArg QuadraticAlgebra.im eqv
    simp at H
    unfold u z
    simp
    linear_combination -H
  have hnq : q.norm = 1 := by unfold q; rw [map_pow,hx,one_pow]
  have hn' : q.re^2-D*q.im^2=1 := by simpa [norm_def,pow_two,mul_assoc] using hnq
  have hz : IsUnit (u^2-D*z^2) := by
    have H : IsUnit (q*v).norm := by rw [map_mul,hnq,one_mul]; exact hv
    simpa [u,z,norm_def,pow_two,mul_assoc] using H
  have eu : u = q.re*v.re+D*q.im*v.im := by simp [u] <;> ring
  have ez : z = q.im*v.re+q.re*v.im := by simp [z] <;> ring
  have hk : LinearMap.ker f ≤ P :=
    readout_kernel D ((p : ℤ_[p])^L) p q.re q.im v.re v.im u z hz eu ez
  have ht : correction p L h = L+T := by unfold correction T n; omega
  have hm : P.map f = Submodule.prod I J := by
    unfold J
    rw [ht]
    apply readout_eq D ((p : ℤ_[p])^L) p q.re q.im v.re v.im u z
      ((p : ℤ_[p])^(L+1)) ((p : ℤ_[p])^(L+T)) hn' hz eu ez
    · rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
    · rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
    · rw [pow_add,im]
      exact mul_dvd_mul (dvd_refl _) ((pow_dvd_pow _ hc).trans (dvd_mul_of_dvd_left d _))
    · rw [pow_add,im]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left d _)
    · rw [pow_succ]; exact dvd_mul_right _ _
    · right
      rw [pow_succ,re]
      simpa using mul_dvd_mul (dvd_refl ((p : ℤ_[p])^L * p))
        ((hu.mul hv).dvd (a := 1))
    · rcases de with he | he
      · right
        rw [he,← pow_mul,Nat.mul_two]
      · left
        rw [pow_add,im]
        exact mul_dvd_mul (dvd_refl _) (by
          simpa using mul_dvd_mul he (show -v.norm ∣ 1 from hv.neg.dvd))
  have hb : P = (Submodule.prod I J).comap f := by
    rw [← hm,Submodule.comap_map_eq,sup_eq_left.mpr hk]
  refine ⟨hm,hb,fun a => ?_⟩
  rw [hb]
  change (f a).1 ∈ I ∧ (f a).2 ∈ J ↔ _
  exact and_congr Ideal.mem_span_singleton Ideal.mem_span_singleton

end Q473Plus.Surface
