import Mathlib

namespace Q473Plus.Effect.Atlas.Query
variable {K I : Type*} [Field K] [Fintype I]

theorem chart_quotient_finrank (D : Submodule K (I → K)) {t : ℕ}
    (h : Module.finrank K D + t = Fintype.card I) :
    Module.finrank K ((I → K) ⧸ D) = t := by
  have hd := D.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at hd
  omega

theorem chart_quotient_finrank_eq (D E : Submodule K (I → K))
    (h : Module.finrank K D = Module.finrank K E) :
    Module.finrank K ((I → K) ⧸ D) = Module.finrank K ((I → K) ⧸ E) := by
  have hd := D.finrank_quotient_add_finrank
  have he := E.finrank_quotient_add_finrank
  omega

end Q473Plus.Effect.Atlas.Query

