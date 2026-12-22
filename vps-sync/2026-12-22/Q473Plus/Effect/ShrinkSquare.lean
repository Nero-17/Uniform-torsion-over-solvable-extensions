import Q473Plus.Effect.SpreadSquare
namespace Q473Plus.Effect.RelativeConstants
open Polynomial
variable {R S K L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]

theorem refine_away {r : R} (a : R) (hn : r*a ≠ 0) {u : Localization.Away r →+* K}
    (ur : u.comp (algebraMap R _) = algebraMap R K) :
    ∃ (v : Localization.Away (r*a) →+* K) (t : Localization.Away r →+* Localization.Away (r*a)),
      Function.Injective v ∧ v.comp (algebraMap R _) = algebraMap R K ∧ v.comp t = u := by
  have hh := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hn
  let v : Localization.Away (r*a) →+* K := IsLocalization.Away.lift (r*a) (isUnit_iff_ne_zero.mpr hh)
  have hv (x : R) : v (algebraMap R _ x) = algebraMap R K x :=
    IsLocalization.Away.lift_eq (r*a) (isUnit_iff_ne_zero.mpr hh) x
  have eq : v.comp (algebraMap R _) = algebraMap R K := RingHom.ext hv
  obtain ⟨t,_,e⟩ := local_square (RingHom.id R) (RingHom.id K) (by simp) r (r*a)
    (dvd_mul_right r a) u v ur eq
  refine ⟨v,t,?_,eq,e.trans (RingHom.id_comp _)⟩
  apply (injective_iff_map_eq_zero v).mpr
  intro x hx
  obtain ⟨⟨b,y⟩,ht⟩ := IsLocalization.surj (Submonoid.powers (r*a)) x
  change x * algebraMap R _ y.val = algebraMap R _ b at ht
  have hb := congrArg v ht
  rw [map_mul,hx,zero_mul,hv] at hb
  have be : b = 0 := IsFractionRing.injective R K (hb.symm.trans (map_zero _).symm)
  rw [be,map_zero] at ht
  exact (IsLocalization.map_units (Localization.Away (r*a)) y).mul_left_inj.mp
    (ht.trans (zero_mul _).symm)

theorem shrink_square (f : R →+* S) (g : K →+* L)
    (comm : (algebraMap S L).comp f = g.comp (algebraMap R K))
    {r : R} {s : S} (hr : r ≠ 0) (hs : s ≠ 0) (dvd : f r ∣ s)
    {u : Localization.Away r →+* K} {j : Localization.Away s →+* L}
    (ur : u.comp (algebraMap R _) = algebraMap R K) (js : j.comp (algebraMap S _) = algebraMap S L)
    {q : Polynomial (Localization.Away r)} {w : Localization.Away s}
    (m : q.Monic) (se : q.Separable) (hz : (q.map u).eval₂ g (j w) = 0)
    (a : R) (ha : a ≠ 0) :
    r*a ≠ 0 ∧ s*f a ≠ 0 ∧ f (r*a) ∣ s*f a ∧
    ∃ (u' : Localization.Away (r*a) →+* K) (j' : Localization.Away (s*f a) →+* L)
      (i' : Localization.Away (r*a) →+* Localization.Away (s*f a))
      (q' : Polynomial (Localization.Away (r*a))) (w' : Localization.Away (s*f a)),
      Function.Injective u' ∧ Function.Injective j' ∧
      u'.comp (algebraMap R _) = algebraMap R K ∧ j'.comp (algebraMap S _) = algebraMap S L ∧
      i'.comp (algebraMap R _) = (algebraMap S _).comp f ∧ j'.comp i' = g.comp u' ∧
      q'.map u' = q.map u ∧ q'.Monic ∧ q'.natDegree = q.natDegree ∧ q'.Separable ∧
      j' w' = j w ∧ ∃ h : q'.eval₂ i' w' = 0, j' (AdjoinRoot.lift i' w' h (AdjoinRoot.root q')) = j w := by
  have fd : f a ≠ 0 := by
    intro h
    have e := DFunLike.congr_fun comm a
    simp only [RingHom.comp_apply,h,map_zero] at e
    exact ha (IsFractionRing.injective R K (g.injective (by rw [map_zero,map_zero,e])))
  have dv : f (r*a) ∣ s*f a := by rw [map_mul]; exact mul_dvd_mul dvd dvd_rfl
  obtain ⟨u',t,hu',ur',tu⟩ := refine_away a (mul_ne_zero hr ha) ur
  obtain ⟨j',l,hj',js',lj⟩ := refine_away (f a) (mul_ne_zero hs fd) js
  obtain ⟨i',ir',sq'⟩ := local_square f g comm (r*a) (s*f a) dv u' j' ur' js'
  have hq : (q.map t).map u' = q.map u := by rw [Polynomial.map_map,tu]
  have hw : j' (l w) = j w := DFunLike.congr_fun lj w
  have nt : Nontrivial (Localization.Away (r*a)) := u'.domain_nontrivial
  refine ⟨mul_ne_zero hr ha,mul_ne_zero hs fd,dv,u',j',i',q.map t,l w,hu',hj',ur',js',ir',sq',
    hq,m.map _,m.natDegree_map _,se.map,hw,?_⟩
  have h : (q.map t).eval₂ i' (l w) = 0 := by
    apply hj'
    rw [Polynomial.hom_eval₂,hw,sq',← Polynomial.eval₂_map,hq,hz,map_zero]
  exact ⟨h,by rw [AdjoinRoot.lift_root,hw]⟩
#print axioms shrink_square
end Q473Plus.Effect.RelativeConstants
