import FullKRF.TerminalBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier

/-! # Finite-time obstruction for the marked limit -/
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

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Operator

variable [ConnectedSpace M] [NeZero n]

/-- Classification gives a spatial minimum at every point, so the scalar
evolution provides a lower bound for the ordinary time derivative. -/
theorem homogeneous_growth (h : F.KappaSolution J κ) (ht : t < 0) (x : M) :
    ∃ d, HasDerivAt (fun s => F.S.scalar s x) d t ∧
      2 * (1 / (n:ℝ)) * F.S.scalar t x ^ 2 ≤ d := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let G := Metric.Family.flowG F.S
  have hm : IsLocalMin (F.S.scalar t) x :=
    Eventually.of_forall (fun y => (h.theorem_3_3.scalar_constant ht.le x y).le)
  have hr := (smoothOfSolution F.S F.onPast).scalarRegular
  have hspace := hr.scalar_space t ht.le
  have hgrad := hr.scalar_grad t ht.le x
  have hl : 0 ≤ Family.laplacianAt G t (F.S.scalar t) x :=
    Family.laplacian_nonnegative_at_spatial_min_family G t hm (hspace x)
      (Eventually.of_forall hspace) hgrad
  have he := scalarEvolutionEquationOn_of_isSolutionOn F.S F.onPast ⟨t,ht⟩ x
  refine ⟨Family.laplacianAt G t (F.S.scalar t) x + 2 * Metric.Family.ricciNorm F.S t x,
    he.hasDerivAt (Iic_mem_nhds ht), ?_⟩
  rw [mul_assoc]
  have hric := ricciNorm_ge_scalar_sq_div_finrank F.S t x
  rw [finrank_euclideanSpace_fin] at hric
  exact le_add_of_nonneg_of_le hl (mul_le_mul_of_nonneg_left hric (by norm_num))

/-- A marked limit slice at depth at least twice the dimension contradicts
the terminal upper bound. The estimate also works after a small time shift. -/
theorem no_deep_unit (h : F.KappaSolution J κ) (x : M)
    (ht : 2 * (n:ℝ) ≤ -t) (hx : F.S.scalar t x = 1) (hend : F.S.scalar 0 x ≤ 4) : False := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ht' : t < 0 := by linarith
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  have hc : ContinuousOn (fun r => F.S.scalar r x) (Icc t 0) :=
    F.onPast.scalarCont.comp (f := fun r => (r,x))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr.2,mem_univ _⟩)
  obtain ⟨r,hr,hs⟩ := exists_deriv_eq_slope (fun s => F.S.scalar s x) ht' hc
    (fun u hu => (homogeneous_growth h hu.2 x).choose_spec.1.differentiableAt.differentiableWithinAt)
  have h1 := AncientFlow.scalar_monotone_of_bounded h.kahler h.bk h.bounded x
    (mem_Iic.mpr ht'.le) (mem_Iic.mpr hr.2.le) hr.1.le
  change F.S.scalar t x ≤ F.S.scalar r x at h1
  rw [hx] at h1
  obtain ⟨d,hd,hg⟩ := homogeneous_growth h hr.2 x
  rw [hd.deriv,hx,zero_sub] at hs
  have hl : 2 / (n:ℝ) ≤ d := by
    rw [show 2 / (n:ℝ) = 2*(1/(n:ℝ)) by ring]
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)).trans hg
  have hh := (div_le_div_iff₀ hn (neg_pos.mpr ht')).mp (hl.trans_eq hs)
  nlinarith [mul_le_mul_of_nonneg_right hend hn.le]

end Paper
end AncientKRF
end
