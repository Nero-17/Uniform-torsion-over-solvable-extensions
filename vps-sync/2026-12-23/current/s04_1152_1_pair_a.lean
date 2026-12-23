import Mathlib

namespace Q473.CE74.Gotzmann1152
noncomputable section
open MvPolynomial

def hilbert (a N : ℕ) (i : Fin 3) (t : ℕ) : ℕ :=
  let b := 2 * N * t
  if i = 0 then b ^ a else if i = 1 then b ^ a - (b - 1) ^ a
  else 3 ^ a * b ^ (2 * a)

def truncation (p : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  if t < d then Nat.choose (n + t - 1) t else p t

theorem adjacent (p : ℕ → ℕ) (n d : ℕ) (e : Fin 2) :
    truncation p n d (d + e.val) = p (d + e.val) :=
  if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))

variable (k : Type) [CommRing k]

structure Patch (p : ℕ → ℕ) (n d : ℕ) where
  vars : ℕ
  equations : List (MvPolynomial (Fin vars) k)
  rows : (e : Fin 2) →
    Fin (Nat.choose (n + (d + e.val) - 1) (d + e.val) -
      truncation p n d (d + e.val)) →
    MvPolynomial (Fin n) (MvPolynomial (Fin vars) k)

variable {k} {a N : ℕ} {n d : Fin 3 → ℕ}
abbrev Triple (k : Type) [CommRing k] (a N : ℕ) (n d : Fin 3 → ℕ) :=
  (i : Fin 3) → Patch k (hilbert a N i) (n i) (d i)

variable (C : Triple k a N n d)
abbrev Coord := Σ i : Fin 3, Fin (C i).vars
abbrev Param := MvPolynomial (Coord C) k

def inc (i : Fin 3) : MvPolynomial (Fin (C i).vars) k →+* Param C :=
  (rename (fun x => (⟨i,x⟩ : Coord C))).toRingHom

def relations : Ideal (Param C) :=
  Ideal.span {f | ∃ i, ∃ g ∈ (C i).equations, f = inc C i g}

theorem chart_test {B : Type} [CommRing B] (φ : Param C →+* B) :
    relations C ≤ RingHom.ker φ ↔
      ∀ i, ∀ g ∈ (C i).equations, (φ.comp (inc C i)) g = 0 := by
  rw [relations, Ideal.span_le]
  constructor
  · intro h i g hg
    exact RingHom.mem_ker.mp (h ⟨i,g,hg,rfl⟩)
  · rintro h f ⟨i,g,hg,rfl⟩
    exact RingHom.mem_ker.mpr (h i g hg)

abbrev Base := Param C ⧸ relations C
def coeff (i : Fin 3) := (Ideal.Quotient.mk (relations C)).comp (inc C i)

theorem universal_test (i : Fin 3) (g) (hg : g ∈ (C i).equations) :
    coeff C i g = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,g,hg,rfl⟩)

def point {B : Type} [CommRing B] (φ : Param C →+* B)
    (h : ∀ i, ∀ g ∈ (C i).equations, (φ.comp (inc C i)) g = 0) :
    Base C →+* B :=
  Ideal.Quotient.lift (relations C) φ
    (fun _ hx => RingHom.mem_ker.mp ((chart_test C φ).mpr h hx))

theorem point_coeff {B : Type} [CommRing B] (φ : Param C →+* B)
    (h : ∀ i, ∀ g ∈ (C i).equations, (φ.comp (inc C i)) g = 0)
    (i : Fin 3) (f : MvPolynomial (Fin (C i).vars) k) :
    point C φ h (coeff C i f) = φ (inc C i f) := rfl

def generators (i : Fin 3) : Set (MvPolynomial (Fin (n i)) (MvPolynomial (Fin (C i).vars) k)) :=
  {f | ∃ e j, f = (C i).rows e j}

def family (i : Fin 3) : Ideal (MvPolynomial (Fin (n i)) (Base C)) :=
  Ideal.map (MvPolynomial.map (coeff C i)) (Ideal.span (generators C i))

theorem specialize_power {B : Type} [CommRing B] (φ : Base C →+* B)
    (i : Fin 3) (m : ℕ) :
    Ideal.map (MvPolynomial.map φ) (family C i ^ m) =
      (Ideal.span (MvPolynomial.map (φ.comp (coeff C i)) '' generators C i)) ^ m := by
  have h : (MvPolynomial.map φ).comp (MvPolynomial.map (coeff C i)) =
      (MvPolynomial.map (φ.comp (coeff C i)) :
        MvPolynomial (Fin (n i)) (MvPolynomial (Fin (C i).vars) k) →+*
          MvPolynomial (Fin (n i)) B) := by
    ext <;> simp
  rw [Ideal.map_pow, family, Ideal.map_map, h, Ideal.map_span]

theorem specialize_twice {B T : Type} [CommRing B] [CommRing T]
    (φ : Base C →+* B) (ψ : B →+* T) (i : Fin 3) (m : ℕ) :
    Ideal.map (MvPolynomial.map ψ) (Ideal.map (MvPolynomial.map φ) (family C i ^ m)) =
    Ideal.map (MvPolynomial.map (ψ.comp φ)) (family C i ^ m) := by
  rw [Ideal.map_map]
  have h : (MvPolynomial.map ψ).comp (MvPolynomial.map φ) =
      (MvPolynomial.map (ψ.comp φ) : MvPolynomial (Fin (n i)) (Base C) →+*
        MvPolynomial (Fin (n i)) T) := by
    ext <;> simp
  rw [h]

def atlas (count : Fin 3 → ℕ)
    (P : ∀ i, Fin (count i) → Patch k (hilbert a N i) (n i) (d i))
    (c : ∀ i, Fin (count i)) : Triple k a N n d :=
  fun i => P i (c i)

theorem atlas_cover (count : Fin 3 → ℕ)
    (P : ∀ i, Fin (count i) → Patch k (hilbert a N i) (n i) (d i))
    (test : ∀ i, Patch k (hilbert a N i) (n i) (d i) → Prop) :
    (∀ i, ∃ c, test i (P i c)) ↔
      ∃ c, ∀ i, test i (atlas count P c i) := by
  constructor
  · intro h
    choose c hc using h
    exact ⟨c,hc⟩
  · rintro ⟨c,hc⟩ i
    exact ⟨c i,hc i⟩

end
end Q473.CE74.Gotzmann1152