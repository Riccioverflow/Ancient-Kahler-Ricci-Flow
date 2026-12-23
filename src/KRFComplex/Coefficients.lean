import KRFComplex.Joint
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteOrder

/-! # Smooth convergence of the coefficients in the parallel equation -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence
namespace AncientKRF.Parallel
set_option maxHeartbeats 1100000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {l : Filter ℕ} [l.NeBot] {G : ℕ → SmoothRiemannianMetric I M}
  {g R : SmoothRiemannianMetric I M} {J : TangentJ I M} {K : ℕ → TangentJ I M}

open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel
open DifferentialGeometry.Geometry.Metric.Convergence.Coordinates
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Calculus.MapConvergence

section
variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private structure SmoothLimit (S : Set U) (f : ℕ → U → V) (g : U → V) : Prop where
  seq : ∀ i, ContDiffOn ℝ ∞ (f i) S
  lim : ContDiffOn ℝ ∞ g S
  jets : MapCInfConvergenceOnCompacts S f g

private theorem SmoothLimit.linear {S : Set U} (hs : IsOpen S)
    {f : ℕ → U → V} {g : U → V} (T : V →L[ℝ] W) (h : SmoothLimit S f g) :
    SmoothLimit S (fun i y => T (f i y)) (fun y => T (g y)) :=
  ⟨fun i => T.contDiff.comp_contDiffOn (h.seq i), T.contDiff.comp_contDiffOn h.lim,
    mapCInfConvergence_clm hs T h.jets h.seq h.lim⟩

private theorem SmoothLimit.sum {ι : Type*} [Fintype ι] {S : Set U} (hs : IsOpen S)
    {f : ι → ℕ → U → V} {g : ι → U → V} (h : ∀ i, SmoothLimit S (f i) (g i)) :
    SmoothLimit S (fun m x => ∑ i, f i m x) (fun x => ∑ i, g i x) := by
  refine ⟨fun m => ContDiffOn.sum fun i _ => (h i).seq m,
    ContDiffOn.sum fun i _ => (h i).lim,?_⟩
  intro K hK hKS p
  have hp : (p : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  exact MapCPConvergenceOn.sum_of_contDiffOn Finset.univ hs hKS
    (fun i _ => (h i).jets K hK hKS p)
    (fun i _ m => ((h i).seq m).of_le hp) (fun i _ => (h i).lim.of_le hp)
end

private def component (i j k : Fin (Module.finrank ℝ E)) : ℝ →L[ℝ] Coeff E :=
  let b := chartModelBasis E
  (ContinuousLinearMap.smulRightL ℝ E (End E) (b.coord i).toContinuousLinearMap).comp
    ((ContinuousLinearMap.smulRightL ℝ E E (b.coord j).toContinuousLinearMap).comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b k)))

private def actionMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Coeff E →L[ℝ] End E →L[ℝ] Coeff E :=
  let c := ContinuousLinearMap.compL ℝ E E E
  ((ContinuousLinearMap.compL ℝ (End E) (End E →L[ℝ] End E) (Coeff E)).flip (c-c.flip)).comp
    (ContinuousLinearMap.compL ℝ E (End E) (End E)).flip

theorem action_gamma_converges (hc : MetricCInfConvergenceOnCompacts G g R) (a : M) :
    MapCInfConvergenceOnCompacts (region I a)
      (fun m y => action (gamma (G m) a y)) (fun y => action (gamma g a y)) := by
  have hg (i j : Fin (Module.finrank ℝ E)) :
      MapCInfConvergenceOnCompacts (region I a)
        (fun m => Metric.Coordinates.chartGramOnE (G m) a i j)
        (Metric.Coordinates.chartGramOnE g a i j) := by
    intro C hC hCs p
    have ht := hCs.trans interior_subset
    exact mapCPConvergence_chartGramOnE_of_metricCP G g R a hC ht p
      (hc _ (hC.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono ht)) p) i j
  have hΓ (i j k : Fin (Module.finrank ℝ E)) :
      SmoothLimit (region I a) (fun m => chartChristoffel (G m) a i j k)
        (chartChristoffel g a i j k) :=
    ⟨fun m => Operator.chartChristoffel_contDiffOn_interior (G m) a i j k,
      Operator.chartChristoffel_contDiffOn_interior g a i j k,
      mapCInfConvergence_chartChristoffel_of_gram G g a isOpen_interior interior_subset hg i j k⟩
  have hA := SmoothLimit.sum isOpen_interior fun i =>
    SmoothLimit.sum isOpen_interior fun j => SmoothLimit.sum isOpen_interior fun k =>
      SmoothLimit.linear isOpen_interior (component (E := E) i j k) (hΓ i j k)
  exact (SmoothLimit.linear isOpen_interior (actionMap E) hA).jets

end AncientKRF.Parallel
end
