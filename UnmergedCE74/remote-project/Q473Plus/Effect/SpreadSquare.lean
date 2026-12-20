import Q473Plus.Effect.SpreadMonic
namespace Q473Plus.Effect.RelativeConstants
variable {S L : Type} [CommRing S] [IsDomain S] [Field L] [Algebra S L] [IsFractionRing S L]

theorem spread_root_away (S : Type) [CommRing S] [IsDomain S] [Algebra S L] [IsFractionRing S L]
    (z : L) (d : S) (hd : d ≠ 0) :
    ∃ s : S, s ≠ 0 ∧ d ∣ s ∧ ∃ (j : Localization.Away s →+* L) (w : Localization.Away s),
      Function.Injective j ∧ j.comp (algebraMap S _) = algebraMap S L ∧ j w = z ∧
      ∀ {R : Type} [CommRing R] (i : R →+* Localization.Away s) (p : Polynomial R),
        p.eval₂ (j.comp i) z = 0 →
        ∃ h : p.eval₂ i w = 0, j (AdjoinRoot.lift i w h (AdjoinRoot.root p)) = z := by
  obtain ⟨b,t,ht,et⟩ := IsFractionRing.div_surjective S z
  let s := d * t
  let a := d * b
  have hs : s ∈ nonZeroDivisors S := mul_mem (mem_nonZeroDivisors_of_ne_zero hd) ht
  have e : algebraMap S L a / algebraMap S L s = z := by
    dsimp only [a,s]
    rw [map_mul,map_mul,mul_div_mul_left _ _ ((map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hd),et]
  have hn : algebraMap S L s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  let j : Localization.Away s →+* L := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hn)
  have hj (x : S) : j (algebraMap S _ x) = algebraMap S L x :=
    IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr hn) x
  have inj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro x hx
    obtain ⟨⟨b,t⟩,ht⟩ := IsLocalization.surj (Submonoid.powers s) x
    change x * algebraMap S _ t.val = algebraMap S _ b at ht
    have hb := congrArg j ht
    rw [map_mul, hx, zero_mul, hj] at hb
    have be : b = 0 := IsFractionRing.injective S L (hb.symm.trans (map_zero _).symm)
    rw [be, map_zero] at ht
    exact (IsLocalization.map_units (Localization.Away s) t).mul_left_inj.mp
      (ht.trans (zero_mul _).symm)
  let w : Localization.Away s := algebraMap S _ a * IsLocalization.Away.invSelf s
  have hw : j w = z := by
    rw [← e, eq_div_iff hn, ← hj s, ← map_mul]
    dsimp only [w]
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf s), IsLocalization.Away.mul_invSelf,
      mul_one, hj]
  refine ⟨s, fun h => hn (by rw [h,map_zero]), dvd_mul_right d t,j,w,inj,RingHom.ext hj,hw,?_⟩
  intro R _ i p hp
  have h : p.eval₂ i w = 0 := inj (by rw [Polynomial.hom_eval₂, hw, hp, map_zero])
  exact ⟨h, by rw [AdjoinRoot.lift_root,hw]⟩
#print axioms spread_root_away
end Q473Plus.Effect.RelativeConstants
namespace Q473Plus.Effect.RelativeConstants
open Polynomial
variable {R S K L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]

theorem local_square {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] (f : R →+* S) (g : K →+* L)
    (comm : (algebraMap S L).comp f = g.comp (algebraMap R K))
    (r : R) (s : S) (dvd : f r ∣ s) [IsLocalization.Away r A] [IsLocalization.Away s B]
    (u : A →+* K) (j : B →+* L)
    (ur : u.comp (algebraMap R _) = algebraMap R K)
    (js : j.comp (algebraMap S _) = algebraMap S L) :
    ∃ i : A →+* B,
      i.comp (algebraMap R _) = (algebraMap S _).comp f ∧ j.comp i = g.comp u := by
  let b := (algebraMap S B).comp f
  have unit : IsUnit (b r) := isUnit_of_dvd_unit (map_dvd (algebraMap S _) dvd)
    (IsLocalization.Away.algebraMap_isUnit s)
  let i : A →+* B := IsLocalization.Away.lift r unit
  have ir : i.comp (algebraMap R _) = b := RingHom.ext (IsLocalization.Away.lift_eq r unit)
  have sq : j.comp i = g.comp u := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    rw [RingHom.comp_assoc,ir,RingHom.comp_assoc,ur]
    dsimp only [b]
    rw [← RingHom.comp_assoc,js,comm]
  exact ⟨i,ir,sq⟩


theorem spread_square (f : R →+* S) (g : K →+* L)
    (comm : (algebraMap S L).comp f = g.comp (algebraMap R K))
    (p : Polynomial K) (hp : p.Monic) (z : L) (hz : p.eval₂ g z = 0) :
    ∃ (r : R) (s : S), r ≠ 0 ∧ s ≠ 0 ∧ f r ∣ s ∧
    ∃ (u : Localization.Away r →+* K) (j : Localization.Away s →+* L)
      (i : Localization.Away r →+* Localization.Away s)
      (q : Polynomial (Localization.Away r)) (w : Localization.Away s),
      Function.Injective u ∧ Function.Injective j ∧
      u.comp (algebraMap R _) = algebraMap R K ∧ j.comp (algebraMap S _) = algebraMap S L ∧
      i.comp (algebraMap R _) = (algebraMap S _).comp f ∧ j.comp i = g.comp u ∧
      q.map u = p ∧ q.Monic ∧ q.natDegree = p.natDegree ∧ (p.Separable → q.Separable) ∧
      j w = z ∧ ∃ h : q.eval₂ i w = 0, j (AdjoinRoot.lift i w h (AdjoinRoot.root q)) = z := by
  obtain ⟨r,hr,u,q,hu,ur,hq,m,n,sep⟩ := spread_monic R p hp
  have fd : f r ≠ 0 := by
    intro h
    have e := DFunLike.congr_fun comm r
    simp only [RingHom.comp_apply,h,map_zero] at e
    exact hr (IsFractionRing.injective R K (g.injective (by rw [map_zero,map_zero,e])))
  obtain ⟨s,hs,dvd,j,w,hj,js,hw,roots⟩ := spread_root_away S z (f r) fd
  obtain ⟨i,ir,sq⟩ := local_square f g comm r s dvd u j ur js
  refine ⟨r,s,hr,hs,dvd,u,j,i,q,w,hu,hj,ur,js,ir,sq,hq,m,n,sep,hw,roots i q ?_⟩
  rw [sq, ← Polynomial.eval₂_map, hq, hz]
#print axioms spread_square
end Q473Plus.Effect.RelativeConstants
