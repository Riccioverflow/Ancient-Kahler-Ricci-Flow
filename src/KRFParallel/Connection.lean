import KRFParallel.Operators
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.BilinearCoefficients
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-!
# The connection in a fixed chart

Use spatial convergence of the Gram matrix to control the Christoffel
operator in the product filter of indices and moving base points.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.Convergence.Coordinates
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Calculus.MapConvergence
namespace AncientKRF.Parallel
set_option maxHeartbeats 1100000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev region (I : ModelWithCorners ℝ E H) (a : M) := interior (extChartAt I a).target

def gamma (g : SmoothRiemannianMetric I M) (a : M) (y : E) : Coeff E :=
  let b := chartModelBasis E
  ∑ i, ∑ j, ∑ k, (b.coord i).toContinuousLinearMap.smulRight
    ((b.coord j).toContinuousLinearMap.smulRight (chartChristoffel g a i j k y • b k))

theorem gamma_apply (g : SmoothRiemannianMetric I M) (a : M) (y v w : E) :
    gamma g a y v w = ∑ i, ∑ j, ∑ k,
      ((chartModelBasis E).repr v i * (chartModelBasis E).repr w j *
        chartChristoffel g a i j k y) • chartModelBasis E k := by
  simp only [gamma,sum_apply,ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_smul,mul_assoc]
  rfl

theorem gamma_correction (g : SmoothRiemannianMetric I M) (a x : M)
    (v : TangentSpace I x) (w : E) :
    gamma g a (extChartAt I a x) (trivToE I a x v) w =
      christoffelCorrection g a x w v := by
  rw [gamma_apply,christoffelCorrection_apply]

theorem gamma_smooth (g : SmoothRiemannianMetric I M) (a : M) :
    ContDiffOn ℝ ∞ (gamma g a) (region I a) := by
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  simp only [gamma_apply]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_
  exact (contDiffOn_const.mul (Operator.chartChristoffel_contDiffOn_interior g a i j k)).smul
    contDiffOn_const

theorem joint_of_compacts {l : Filter ℕ} (hl : l ≤ atTop)
    {s : Set E} (hs : IsOpen s) {f : ℕ → E → ℝ} {g : E → ℝ}
    (h : MapCInfConvergenceOnCompacts s f g) (hc : ContinuousOn g s)
    {x : E} (hx : x ∈ s) :
    Tendsto (fun p : ℕ × E => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨K,hK,hxK,hKs⟩ := exists_compact_subset hs hx
  have hu := tendstoUniformlyOn_of_cPConvergence (h K hK hKs 0)
  have hu' : TendstoUniformlyOn (fun p : ℕ × E => f p.1) g (l ×ˢ 𝓝 x) K := by
    rw [_root_.Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    exact tendsto_fst.eventually ((hu ε hε).filter_mono hl)
  exact hu'.tendsto_comp ((hc x hx).mono hKs) (g := Prod.snd)
    (by rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hxK)]; exact tendsto_snd)

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem gamma_limit {l : Filter ℕ} (hl : l ≤ atTop)
    {G : ℕ → SmoothRiemannianMetric I M} {g R : SmoothRiemannianMetric I M}
    (hc : MetricCInfConvergenceOnCompacts G g R)
    (a : M) {x : E} (hx : x ∈ region I a) :
    Tendsto (fun p : ℕ × E => gamma (G p.1) a p.2) (l ×ˢ 𝓝 x) (𝓝 (gamma g a x)) := by
  have hg (i j : Fin (Module.finrank ℝ E)) :
      MapCInfConvergenceOnCompacts (region I a)
        (fun n => Metric.Coordinates.chartGramOnE (G n) a i j)
        (Metric.Coordinates.chartGramOnE g a i j) := by
    intro K hK hKs p
    have ht := hKs.trans interior_subset
    exact mapCPConvergence_chartGramOnE_of_metricCP G g R a hK ht p
      (hc _ (hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono ht)) p) i j
  have hΓ (i j k : Fin (Module.finrank ℝ E)) :=
    mapCInfConvergence_chartChristoffel_of_gram G g a isOpen_interior interior_subset hg i j k
  refine tendsto_operator fun v => tendsto_operator fun w => ?_
  simp only [gamma_apply]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => ?_
  have ht := joint_of_compacts hl isOpen_interior (hΓ i j k)
    (Operator.chartChristoffel_contDiffOn_interior g a i j k).continuousOn hx
  exact (tendsto_const_nhds.mul ht).smul tendsto_const_nhds

end AncientKRF.Parallel
