import s03_819_rootcoords
import s03_645_matrixrange

namespace Q473.LatticeChange819
open Q473Plus.Surface QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime]

private theorem readout {R : Type*} [CommRing R] (D t a b x y z X Y Z i j k s : R) :
    let M := linMat D a b x y z + linMat D (D*b*t^2) (a*t^2) X Y Z +
      t • semiMat D i j k s
    M 2 0 + M 3 1 = t * (2*s) := by
  simp [linMat, semiMat]
  <;> ring

private theorem cancel (hp : 5 ≤ p) (t s : ℤ_[p]) (ht : t ≠ 0) :
    (p : ℤ_[p])*t ∣ t*(2*s) ↔ (p : ℤ_[p]) ∣ s := by
  have two : IsUnit (2 : ℤ_[p]) := by
    have hh : IsUnit ((2 : ℕ) : ℤ_[p]) := by
      rw [Reduce819.unit_iff, map_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using hh
  constructor
  · rintro ⟨w, hw⟩
    have he : 2*s = (p : ℤ_[p])*w := mul_left_cancel₀ ht (hw.trans (by ring))
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp two
    refine ⟨w*v, ?_⟩
    calc
      s = s * (2*v) := by rw [hv, mul_one]
      _ = (2*s)*v := by ring
      _ = _ := by rw [he]; ring
  · rintro ⟨w, rfl⟩
    exact ⟨2*w, by ring⟩

variable (D : ℤ_[p])
local notation "O₀" => QuadraticAlgebra ℤ_[p] D 0
local notation "Mat₀" => Matrix (Fin 4) (Fin 4) ℤ_[p]

set_option maxHeartbeats 1800000 in
theorem lattice_change (hp : 5 ≤ p) (hD : ¬ IsSquare (PadicInt.toZMod D))
    (u : O₀ˣ) (hs : star (u : O₀) = ↑u⁻¹)
    (q : ℕ) (hq : 2 ≤ q)
    (ho : orderOf (Reduce819.reduce D (u : O₀)) = 2^q - 1) (h L : ℕ) :
    let v := (u : O₀) ^ (2^h : ℕ)
    let a := v.re
    let b := v.im
    let t := (p : ℤ_[p]) ^ L
    IsUnit a ∧ IsUnit b ∧ a^2 - D*b^2 = 1 ∧
    (surfaceF D t 1 a b : Set Mat₀) =
      {M | ∃ x y z X Y Z i j k s : ℤ_[p], M =
        linMat D a b x y z + linMat D (D*b*t^2) (a*t^2) X Y Z +
          t • semiMat D i j k s} ∧
    (∀ M ∈ surfaceF D t 1 a b,
      M ∈ surfaceF D t p a b ↔ (p : ℤ_[p])*t ∣ M 2 0 + M 3 1) ∧
    surfaceF D t p a b < surfaceF D t 1 a b := by
  intro v a b t
  obtain ⟨ha,hb⟩ := RootCoords819.root_coords D hp hD u hs q hq ho h
  have hv : v * star v = 1 := by
    dsimp [v]
    rw [star_pow, hs, ← mul_pow, Units.mul_inv, one_pow]
  have hn : a^2 - D*b^2 = 1 := by
    have hr := congrArg (fun z : O₀ => z.re) hv
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one] at hr
    have hc := Basis819.conjugate_coordinates v
    have h1 : (star v).re = v.re := congrArg Prod.fst hc
    have h2 : (star v).im = -v.im := congrArg Prod.snd hc
    rw [h1, h2] at hr
    change v.re^2 - D*v.im^2 = 1
    linear_combination hr
  have ht : t ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.mpr (by omega : p ≠ 0))
  have new := matrixRange645 D t 1 a b hn
  simp only [one_mul] at new
  have old := matrixRange645 D t p a b hn
  have crit (M : Mat₀) (hm : M ∈ surfaceF D t 1 a b) :
      M ∈ surfaceF D t p a b ↔ (p : ℤ_[p])*t ∣ M 2 0 + M 3 1 := by
    change M ∈ (surfaceF D t 1 a b : Set Mat₀) at hm
    change M ∈ (surfaceF D t p a b : Set Mat₀) ↔ _
    rw [old]
    constructor
    · rintro ⟨x,y,z,X,Y,Z,i,j,k,s,rfl⟩
      rw [readout D t a b x y z X Y Z i j k (p*s)]
      exact (cancel hp t _ ht).mpr ⟨s,rfl⟩
    · rw [new] at hm
      obtain ⟨x,y,z,X,Y,Z,i,j,k,s,rfl⟩ := hm
      rw [readout D t a b x y z X Y Z i j k s]
      intro hd
      obtain ⟨w,hw⟩ := (cancel hp t s ht).mp hd
      exact ⟨x,y,z,X,Y,Z,i,j,k,w,by rw [hw]⟩
  refine ⟨ha,hb,hn,new,crit,lt_of_le_not_ge ?_ ?_⟩
  · intro M hm
    change M ∈ (surfaceF D t p a b : Set Mat₀) at hm
    change M ∈ (surfaceF D t 1 a b : Set Mat₀)
    rw [old] at hm
    rw [new]
    obtain ⟨x,y,z,X,Y,Z,i,j,k,s,rfl⟩ := hm
    exact ⟨x,y,z,X,Y,Z,i,j,k,p*s,rfl⟩
  · intro le
    let W := t • semiMat D 0 0 0 1
    have hw : W ∈ surfaceF D t 1 a b := by
      simpa only [one_mul] using semi_mem D t 1 a b 0 0 0 1
    have hd := (crit W hw).mp (le hw)
    have r : W 2 0 + W 3 1 = t*(2*1) := by
      simp [W, semiMat] <;> ring
    rw [r] at hd
    obtain ⟨w, he⟩ := (cancel hp t 1 ht).mp hd
    have bad := congrArg PadicInt.toZMod he
    simp at bad

end Q473.LatticeChange819
