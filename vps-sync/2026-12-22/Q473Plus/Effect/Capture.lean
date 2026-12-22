import Mathlib
namespace Q473Plus.Effect.RelativeConstants
variable {A B C T : Type} [CommRing A] [IsDomain A] [CommRing B] [CommRing C]
    [CommRing T] [Algebra A B] [Algebra A C] [Algebra A T]
theorem capture_generators [Algebra.FiniteType A B]
    (f : B →ₐ[A] T) (g : C →ₐ[A] T)
    (clear : ∀ x : T, ∃ a : A, a ≠ 0 ∧ ∃ c : C, algebraMap A T a * x = g c) :
    ∃ a : A, a ≠ 0 ∧ ∀ D : Subalgebra A T, g.range ≤ D →
      IsUnit (algebraMap A D a) → f.range ≤ D := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  choose a ha c hc using fun x : B => clear (f x)
  refine ⟨∏ x ∈ s, a x, Finset.prod_ne_zero_iff.mpr (fun x _ => ha x), ?_⟩
  intro D hg hu
  have sub : Algebra.adjoin A (↑s : Set B) ≤ D.comap f := by
    apply Algebra.adjoin_le
    intro x hx
    have u : IsUnit (algebraMap A D (a x)) := by
      rw [← Finset.prod_erase_mul _ _ (show x ∈ s from hx), map_mul, IsUnit.mul_iff] at hu
      exact hu.2
    have m : algebraMap A T (a x) * f x ∈ D := hc x ▸ hg (show g (c x) ∈ g.range from ⟨_,rfl⟩)
    obtain ⟨v,hv⟩ := u
    change f x ∈ D
    have t := D.mul_mem ((↑v⁻¹ : D).property) m
    rw [← mul_assoc,show algebraMap A T (a x) = ((v : D) : T) from congrArg Subtype.val hv.symm,
      ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one,one_mul] at t
    exact t
  rw [hs] at sub
  rintro _ ⟨x,rfl⟩
  exact sub (show x ∈ (⊤ : Subalgebra A B) from trivial)
theorem capture_away {U : Type} [CommRing U] [Algebra B U] [Algebra A U]
    (f : B →ₐ[A] T) (u : U →ₐ[A] T) (a : A) [IsLocalization.Away (algebraMap A B a) U]
    (comp : ∀ x, u (algebraMap B U x) = f x)
    (D : Subalgebra A T) (h : f.range ≤ D) (hu : IsUnit (algebraMap A D a)) :
    u.range ≤ D := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (algebraMap A B a) x
  have eq := congrArg u hb
  rw [map_mul,map_pow,comp,comp,f.commutes] at eq
  have m : u x * algebraMap A T a ^ n ∈ D := eq ▸ h (show f b ∈ f.range from ⟨_,rfl⟩)
  obtain ⟨v,hv⟩ := hu.pow n
  have t := D.mul_mem m ((↑v⁻¹ : D).property)
  have ev : algebraMap A T a ^ n = ((v : D) : T) := by
    rw [hv,Subalgebra.coe_pow]; rfl
  rw [mul_assoc,ev,← Subalgebra.coe_mul,Units.mul_inv,Subalgebra.coe_one,mul_one] at t
  exact t
theorem away_image (f : B →ₐ[A] T) (a : A)
    (unit : IsUnit (algebraMap A T a))
    (ker : ∀ x : B, f x = 0 → algebraMap A B a * x = 0) :
    ∃ u : Localization.Away (algebraMap A B a) →ₐ[A] T,
      Function.Injective u ∧ (∀ x, u (algebraMap B _ x) = f x) ∧
      f.range ≤ u.range ∧ IsUnit (algebraMap A u.range a) := by
  let r := algebraMap A B a
  let U := Localization.Away r
  have hu : IsUnit (f r) := by rwa [show r = algebraMap A B a from rfl,f.commutes]
  let u : U →ₐ[A] T := IsLocalization.Away.liftAlgHom r hu
  have comp : ∀ x, u (algebraMap B U x) = f x := fun x => IsLocalization.Away.lift_eq r hu x
  refine ⟨u,?_,comp,?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj r x
    have eq := congrArg u hb
    rw [map_mul,hx,zero_mul,comp] at eq
    have z := congrArg (algebraMap B U) (ker b eq.symm)
    rw [map_mul,map_zero] at z
    have v : IsUnit (algebraMap B U r) := IsLocalization.Away.algebraMap_isUnit r
    have bz := v.mul_left_cancel (z.trans (mul_zero _).symm)
    exact (v.pow n).mul_right_cancel (hb.trans (bz.trans (zero_mul _).symm))
  · rintro _ ⟨x,rfl⟩
    exact ⟨algebraMap B U x, comp x⟩
  · have h : IsUnit (algebraMap A U a) := IsLocalization.Away.algebraMap_isUnit r
    simpa using h.map u.rangeRestrict
theorem descend_chart [Algebra.FiniteType A B] [Algebra.FiniteType A C]
    (f : B →ₐ[A] T) (g : C →ₐ[A] T)
    (units : ∀ a : A, a ≠ 0 → IsUnit (algebraMap A T a))
    (cf : ∀ x : T, ∃ a : A, a ≠ 0 ∧ ∃ b : B, algebraMap A T a * x = f b)
    (cg : ∀ x : T, ∃ a : A, a ≠ 0 ∧ ∃ c : C, algebraMap A T a * x = g c)
    (kf : ∃ a : A, a ≠ 0 ∧ ∀ x : B, f x = 0 → algebraMap A B a * x = 0)
    (kg : ∃ a : A, a ≠ 0 ∧ ∀ x : C, g x = 0 → algebraMap A C a * x = 0) :
    ∃ a : A, a ≠ 0 ∧ Nonempty (Localization.Away (algebraMap A B a) ≃ₐ[A]
      Localization.Away (algebraMap A C a)) := by
  obtain ⟨p,hp,h⟩ := capture_generators f g cg
  obtain ⟨q,hq,l⟩ := capture_generators g f cf
  obtain ⟨r,hr,rk⟩ := kf
  obtain ⟨s,hs,sk⟩ := kg
  let a := (p*q)*(r*s)
  have ha := mul_ne_zero (mul_ne_zero hp hq) (mul_ne_zero hr hs)
  obtain ⟨u,iu,eu,fu,hu⟩ := away_image f a (units a ha) (by
    intro x hx
    simp only [a,map_mul,mul_assoc]
    rw [mul_left_comm (algebraMap A B r) (algebraMap A B s),rk x hx]; simp)
  obtain ⟨v,iv,ev,gv,hv⟩ := away_image g a (units a ha) (by
    intro x hx
    simp only [a,map_mul,mul_assoc,sk x hx,mul_zero])
  have eq : u.range = v.range := by
    apply le_antisymm
    · apply capture_away f u a eu _ _ hv
      apply h _ gv
      simp only [a,map_mul,IsUnit.mul_iff] at hv
      exact hv.1.1
    · apply capture_away g v a ev _ _ hu
      apply l _ fu
      simp only [a,map_mul,IsUnit.mul_iff] at hu
      exact hu.1.2
  exact ⟨a,ha,⟨(AlgEquiv.ofInjective u iu).trans
    ((Subalgebra.equivOfEq _ _ eq).trans (AlgEquiv.ofInjective v iv).symm)⟩⟩
#print axioms descend_chart
end Q473Plus.Effect.RelativeConstants
