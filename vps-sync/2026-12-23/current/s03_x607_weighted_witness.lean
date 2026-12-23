import Q473Plus.Elliptic.Member
import Q473Plus.Primary

namespace Q473Plus.Elliptic.Theta.Weighted607
open Filter Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge
noncomputable section
variable {d : ℕ} (i : Member 1 d)

def Law (p : ℕ) (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ)
    (b : Fin 2 → ℕ → ℚ) (h : ℕ) : Prop :=
  Nonempty (PrimaryTower i.variety p h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
    ∀ j, (a h j : ℚ) = r j * 2^h + b j h

def weight (S : Finset ℕ) (c : ↥S → Fin 2 → ℚ) : ℝ :=
  ∑ p : ↥S, ∑ j, (c p j : ℝ) * Real.log (p.val : ℝ)

theorem weighted_witness
    (layerFin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (huryn : Set.Finite {x : SolTorsion i.variety | (addOrderOf x).Prime})
    (localLaw : ∀ p : ℕ, p.Prime → ∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ h, Monotone (a h)) ∧ (∀ j, Function.Periodic (b j) 2) ∧
      ∀ᶠ h in atTop, Law i p a r b h) :
    ∃ (S : Finset ℕ) (a : ↥S → ℕ → Fin 2 → ℕ) (r : ↥S → Fin 2 → ℚ)
      (b : ↥S → Fin 2 → ℕ → ℚ) (N : ℕ),
      (∀ p, p ∈ S ↔ Nat.Prime p ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x) ∧
      (∀ p h, Monotone (a p h)) ∧ (∀ p j, Function.Periodic (b p j) 2) ∧
      Function.Periodic (fun h => weight S (fun p j => b p j h)) 2 ∧
      ∀ h ≥ N, (∀ p : ↥S, Law i p.val (a p) (r p) (b p) h) ∧
        Real.log (Nat.card (torsionOver i.variety (solvableLayer i.K h))) =
          weight S r * 2^h + weight S (fun p j => b p j h) := by
  classical
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := layerFin
  have tor : ∀ x : SolTorsion i.variety, 0 < addOrderOf x := by
    intro x
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  have fin : Set.Finite {p : ℕ | p.Prime ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x} := by
    apply (huryn.image addOrderOf).subset
    rintro p ⟨hp,x,hd⟩
    obtain ⟨y,hy,hn⟩ := primeWitness hp hd (tor x)
    have eq : addOrderOf y = p := by
      rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hy) with e | e
      · exact False.elim (hn (by simpa [e] using addOrderOf_nsmul_eq_zero y))
      · exact e
    exact ⟨y, show (addOrderOf y).Prime from eq.symm ▸ hp, eq⟩
  let S := fin.toFinset
  have mem : ∀ p, p ∈ S ↔ Nat.Prime p ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x :=
    fun _ => fin.mem_toFinset
  have pr : ∀ p : ↥S, p.val.Prime := fun p => ((mem _).mp p.property).1
  choose a r b mono per law using fun p : ↥S => localLaw p.val (pr p)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_all.mpr law)
  refine ⟨S,a,r,b,N,mem,mono,per,?_,?_⟩
  · intro h
    exact congrArg (weight S) (funext fun p => funext fun j => per p j h)
  intro h hh
  refine ⟨hN h hh, ?_⟩
  let val : ↥S → ℕ := Subtype.val
  have supp : ∀ p : ℕ, p.Prime → (∃ y : SolTorsion i.variety, p • y = 0 ∧ y ≠ 0) →
      ∃ t, val t = p := by
    rintro p hp ⟨y,hy,hn⟩
    have eq : addOrderOf y = p := by
      rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hy) with e | e
      · exact False.elim (hn (by simpa [e] using addOrderOf_nsmul_eq_zero y))
      · exact e
    exact ⟨⟨p,(mem p).mpr ⟨hp,y,by rw [eq]⟩⟩,rfl⟩
  let e := decompose val pr Subtype.val_injective tor supp (layers i.variety)
  letI : ∀ p : ↥S, Finite (PrimaryTower i.variety p.val h) :=
    fun p => primaryFinite i.variety p.val h
  let t := ((layerEquiv i.variety h).symm.toEquiv.trans (e.restrict h).toEquiv).trans
    (layerProduct (primaryLayers val (layers i.variety)) h)
  have total := log_card_pi (fun p : ↥S => ↥(PrimaryTower i.variety p.val h))
  refine (congrArg (fun m : ℕ => Real.log (m : ℝ)) (Nat.card_congr t)).trans (total.trans ?_)
  unfold weight
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  letI : Fact p.val.Prime := ⟨pr p⟩
  obtain ⟨⟨ep⟩, ex⟩ := hN h hh p
  rw [Nat.card_congr ep.toEquiv, log_card_pi, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : (a p h j : ℝ) = (r p j : ℝ) * 2^h + b p j h := by exact_mod_cast ex j
  rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow, hx]
  ring

end
end Q473Plus.Elliptic.Theta.Weighted607
