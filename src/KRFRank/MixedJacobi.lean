import KRFRank.BisectionRow

/-! # Splitting the mixed Jacobi form into its complex linear and antilinear parts -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

def linePart (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (u v a b : V) : ℝ :=
  T u a v b + T u (J a) v (J b)

def antiPart (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (u v a b : V) : ℝ :=
  T u a v b - T u (J a) v (J b)

include h

theorem mixed_skew (u v a b : V) : T u a v b - T u b v a = T u v a b := by
  have hh := h.cyclic u a v b
  rw [h.skew a v,h.pair v a,h.skew v u] at hh
  linarith only [hh]

theorem anti_symm (u v a b : V) : antiPart T J u v a b = antiPart T J u v b a := by
  have hh := h.mixed_skew u v (J a) (J b)
  rw [h.last_invariant] at hh
  unfold antiPart
  linarith only [hh,h.mixed_skew u v a b]

theorem line_skew (u v a b : V) :
    linePart T J u v a b - linePart T J u v b a = 2 * T u v a b := by
  have hh := h.mixed_skew u v (J a) (J b)
  rw [h.last_invariant] at hh
  unfold linePart
  linarith only [hh,h.mixed_skew u v a b]

theorem line_turn (u v a b : V) :
    linePart T J u (J v) a b = -linePart T J u v a (J b) := by
  simp only [linePart,h.moveJ_last]
  ring

include hom

def mixedRow (u v a : V) : V →ₗ[ℝ] ℝ where
  toFun b := T u a v b
  map_add' b c := by
    rw [h.pair u a v (b+c),h.add₂,h.pair v b u a,h.pair v c u a]
  map_smul' t b := by
    rw [h.pair u a v (t • b),h.smul_second hom,h.pair v b u a]
    rfl

def antiRow (u v a : V) : V →ₗ[ℝ] ℝ :=
  h.mixedRow hom u v a - (h.mixedRow hom u v (J a)).comp J

def lineRow (u v a : V) : V →ₗ[ℝ] ℝ :=
  h.mixedRow hom u v a + (h.mixedRow hom u v (J a)).comp J

theorem line_diag (u a b : V) :
    linePart T J u u a b = h.bisectionRow hom u a b :=
  (h.bisectionRow_split hom u a b).symm

end AncientKRF.KahlerIdentities
end
