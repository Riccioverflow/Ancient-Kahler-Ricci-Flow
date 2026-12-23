import KRFAncient.Peak

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Rigidity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t a b c : ℝ} {x : M} {f k : ℝ → M → ℝ}
omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem constant (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) (d : ℝ) :
    ScalarJet S t x (fun _ _ => d) 0 := by
  have hd := hasDerivAt_const t d
  refine ⟨regular_of_smooth _ _ contMDiff_const,hd.differentiableAt.hasDerivAt,?_⟩
  change deriv (fun _ : ℝ => d) t -
    laplacian (metricCov (S.metric t)) (S.metric t) (fun _ => d) x = _
  rw [hd.deriv,laplacian_const,sub_zero]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem scale (d : ℝ) (hf : ScalarJet S t x f a) :
    ScalarJet S t x (fun r y => d * f r y) (d * a) := by
  simpa only [zero_mul,zero_add] using hf.weight _ (hasDerivAt_const t d)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem minus (hf : ScalarJet S t x f a) (hk : ScalarJet S t x k b) :
    ScalarJet S t x (fun r y => f r y - k r y) (a - b) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (scale (-1) hk)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem total {ι : Type*} [Fintype ι] {u : ι → ℝ → M → ℝ} {d : ι → ℝ}
    (hu : ∀ i, ScalarJet S t x (u i) (d i)) :
    ScalarJet S t x (fun r y => ∑ i, u i r y) (∑ i, d i) := by
  classical
  suffices ∀ s : Finset ι, ScalarJet S t x (fun r y => ∑ i ∈ s, u i r y)
      (∑ i ∈ s, d i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using constant S t x 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hu i).add ih

def polar (f k p : ℝ → M → ℝ) (r : ℝ) (y : M) : ℝ :=
  (1/2) * (p r y - f r y - k r y)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem polar_jet {p : ℝ → M → ℝ} (hf : ScalarJet S t x f a)
    (hk : ScalarJet S t x k b) (hp : ScalarJet S t x p c) :
    ScalarJet S t x (polar f k p) ((1/2)*(c-a-b)) :=
  scale _ (minus (minus hp hf) hk)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem polar_gradient {p : ℝ → M → ℝ} (hf : ScalarJet S t x f a)
    (hk : ScalarJet S t x k b) (hp : ScalarJet S t x p c)
    (zf : gradientFun (S.metric t) (f t) x = 0)
    (zk : gradientFun (S.metric t) (k t) x = 0)
    (zp : gradientFun (S.metric t) (p t) x = 0) :
    gradientFun (S.metric t) (polar f k p t) x = 0 := by
  have u := hf.reg.first.self_of_nhds
  have v := hk.reg.first.self_of_nhds
  have w := hp.reg.first.self_of_nhds
  have q := gradientFun_sub (S.metric t) w u
  rw [zf,zp,sub_zero] at q
  have j := gradientFun_sub (S.metric t) (w.sub u) v
  rw [zk,sub_zero] at j
  have m := gradientFun_const_smul (S.metric t) (1/2) ((w.sub u).sub v)
  exact m.trans ((congrArg ((1/2 : ℝ) • ·) (j.trans q)).trans (smul_zero _))


end Harnack.Rigidity
end AncientKRF
