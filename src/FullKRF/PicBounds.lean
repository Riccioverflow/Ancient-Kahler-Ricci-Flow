import FullKRF.PicMetric
import FullKRF.PicTotal
import KRFRank.DoubleIsometry

/-! # Conversion of the Riemann tensor norm to bounds on the complex variation matrix -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
omit [SigmaCompactSpace M]

omit [T2Space M] in
theorem parts (h : mag G u = 1) :
    G.inner x u.1 u.1 ≤ 1 ∧ G.inner x u.2 u.2 ≤ 1 := by
  have hn (a : Tx) : 0 ≤ G.inner x a a := by
    by_cases he : a = 0
    · simp [he]
    exact (G.pos x a he).le
  unfold mag at h
  constructor <;> linarith [hn u.1,hn u.2]

omit [T2Space M] in
theorem cross_bound (hu : mag G u = 1) (hv : mag G v = 1)
    {p q : Tx} (hp : G.inner x p p = 1) (hq : G.inner x q q = 1)
    (hr : rmNorm G x ≤ L) :
    ‖interlace (paperRm G x) u v p q‖ ≤ 4*L := by
  have h (a b : Tx) (ha : G.inner x a a ≤ 1) (hb : G.inner x b b ≤ 1) :
      ‖(paperRm G x a p b q : ℂ)‖ ≤ L := by
    rw [Complex.norm_real,Real.norm_eq_abs,paperRm,abs_neg]
    refine (rm_component_unit_bound G x (vec4 a p b q) ?_).trans hr
    intro i
    fin_cases i
    · exact ha
    · exact hp.le
    · exact hb
    · exact hq.le
  obtain ⟨h₁,h₂⟩ := parts hu
  obtain ⟨h₃,h₄⟩ := parts hv
  unfold interlace extendPair
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  refine (add_le_add (norm_sub_le _ _) (norm_add_le _ _)).trans ?_
  linarith only [h _ _ h₁ h₃,h _ _ h₂ h₄,h _ _ h₁ h₄,h _ _ h₂ h₃]

def coordinates (G : SmoothRiemannianMetric (𝓡 n) M) (e : Module.Basis (Fin d) ℝ Tx) :=
  frame e (paperRm G x) (Eternal.algebraic G x)

theorem frame_bound (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hr : rmNorm G x ≤ L) : (coordinates G e).Bound (4*L) := by
  intro z w hz hw i j
  unfold coordinates
  rw [frame_cross]
  exact cross_bound ((mag_lift he _).trans ((mass_star z).trans hz))
    ((mag_lift he _).trans hw) (by simp [he]) (by simp [he]) hr

end Isotropic

end Paper
end AncientKRF
end
