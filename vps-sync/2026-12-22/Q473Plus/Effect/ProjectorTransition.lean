import Q473Plus.Effect.LineProjector
namespace Q473Plus.Effect.Payload.LineProjector
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} {P : Matrix (Fin n) (Fin n) R}

def surviving [DecidableEq R] (P : Matrix (Fin n) (Fin n) R) : Finset (Fin n) :=
  Finset.univ.filter fun i => P i i ≠ 0

theorem surviving_cover [DecidableEq R] (h : LineProjector P) :
    Ideal.span (Set.range fun i : surviving P => P i i) = ⊤ := by
  rw [← h.cover]
  apply le_antisymm
  · apply Ideal.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hz : P i i = 0
    · simp only [hz, SetLike.mem_coe, zero_mem]
    exact Ideal.subset_span ⟨⟨i,by simp [surviving,hz]⟩,rfl⟩

def transition (P : Matrix (Fin n) (Fin n) R) (i j : Fin n) (u : R) := u * P i j

theorem cocycle (h : LineProjector P) (i j k : Fin n) (u v : R) (hv : v * P j j = 1) :
    transition P i j u * transition P j k v = transition P i k u := by
  unfold transition
  calc
    _ = u * (v * (P i j * P j k)) := by ring
    _ = _ := by rw [h.minors i j j k,mul_comm (P i k),← mul_assoc v,hv,one_mul]

theorem invertible (h : LineProjector P) (i j : Fin n) (u v : R)
    (hu : u * P i i = 1) (hv : v * P j j = 1) :
    transition P i j u * transition P j i v = 1 :=
  (h.cocycle i j i u v hv).trans hu

theorem frame_change (h : LineProjector P) (i j : Fin n) (u v : R)
    (hu : u * P i i = 1) (hv : v * P j j = 1) (a : R) :
    (h.frame i u hu).symm (h.frame j v hv a) = transition P i j u * a := by
  change u * (a * P i j) = u * P i j * a
  ring

theorem generic_frame {S : Type} [Field S] (h : LineProjector P) (f : R →+* S)
    (i j : Fin n) (hi : f (P i i) ≠ 0) (hj : f (P j j) ≠ 0) :
    IsUnit (f (P i j)) := by
  apply isUnit_iff_ne_zero.mpr
  intro bad
  have eq := congrArg f (h.minors i i j j)
  rw [map_mul,map_mul,bad,zero_mul] at eq
  exact (mul_ne_zero hi hj) eq
end Q473Plus.Effect.Payload.LineProjector
