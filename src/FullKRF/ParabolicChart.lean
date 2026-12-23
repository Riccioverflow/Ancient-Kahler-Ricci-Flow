import FullKRF.MixedMetricBound
import FullKRF.WindowBalls
import KRFComplex.Intrinsic

/-! # Canonical parabolic neighborhoods in the topology of pointed Ricci flow convergence -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Connection

/-- The same squared norm of the complex structure difference as in
Definition 3.7, now taken in the terminal metric on the model. -/
def complexFrameSq (g : SmoothRiemannianMetric (𝓡 n) M)
    (K L : TangentJ (𝓡 n) M) (z : M) : ℝ :=
  ∑ i, let e := smoothOrthoFrameBasis g z i
       let w := K z e - L z e
       g.inner z w w

omit [T2Space M] [SigmaCompactSpace M] in
theorem complexFrameSq_bound [NeZero n] {δ : ℝ}
    (g : SmoothRiemannianMetric (𝓡 n) M) (K L : TangentJ (𝓡 n) M) (z : M)
    (h : ∀ v, Real.sqrt (g.inner z (K z v - L z v) (K z v - L z v)) ≤
      δ / ((n:ℝ)+1) * Real.sqrt (g.inner z v v)) :
    complexFrameSq g K L z ≤ δ^2 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let A := smoothOrthoFrameBasis g z
  have hb (i : Fin d) : g.inner z (A i) (A i) = 1 := by
    unfold A
    rw [smoothOrthoFrameBasis_apply]
    simpa using smoothOrthoFrame_orthonormal_at_center g z i i
  let r := δ / ((n:ℝ)+1)
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      g.inner z (K z (A i) - L z (A i)) (K z (A i) - L z (A i)) ≤ r^2 := by
    have he := h (A i)
    rw [hb,Real.sqrt_one,mul_one] at he
    exact (Real.sqrt_le_iff.mp he).2
  apply (Finset.sum_le_sum hi).trans
  calc
    _ = (n:ℝ) * r^2 := by simp [d]
    _ ≤ ((n:ℝ)+1)^2 * r^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ = δ^2 := by
      rw [← mul_pow,show ((n:ℝ)+1)*r = δ from mul_div_cancel₀ _ (by positivity)]

/-- One pointed, time-independent comparison on the entire closed time window.
Both radius R balls lie in the comparison region. We retain the spatial
estimate relative to the terminal model metric. The mixed bound uses the
model metric at time t and the same tolerance on the full closed interval.
The extensions agree with the actual pullbacks on a neighborhood of K. -/
structure ParabolicChart (S : SolutionFamily (I := 𝓡 n) (M := M))
    (J : TangentJ (𝓡 n) M) (x : M) (κ R ε : ℝ) (p : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [smooth : IsManifold (𝓡 n) ∞ X]
  [sep : T2Space X]
  [sigma : SigmaCompactSpace X]
  [conn : ConnectedSpace X]
  [noncompact : NoncompactSpace X]
  F : AncientFlow (𝓡 n) X
  L : TangentJ (𝓡 n) X
  solution : F.KappaSolution L κ
  o : X
  unit : F.S.scalar 0 o = 1
  φ : PartialDiffeomorph (𝓡 n) (𝓡 n) X M ∞
  center : φ o = x
  K : Set X
  compact : IsCompact K
  model_ball : riemannianClosedBallOf (F.S.metric 0) o R ⊆ K
  flow_ball : riemannianClosedBallOf (S.metric 0) x R ⊆ φ '' K
  U : Set X
  openU : IsOpen U
  inside : K ⊆ U
  source : U ⊆ φ.source
  g : ℝ → SmoothRiemannianMetric (𝓡 n) X
  Jpull : TangentJ (𝓡 n) X
  metric : ∀ t ∈ Icc (-R) 0, ∀ z ∈ U, ∀ v w,
    (g t).inner z v w = (S.metric t).inner (φ z)
      (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z w)
  complex : ∀ z ∈ U, ∀ v,
    mfderiv (𝓡 n) (𝓡 n) φ z (Jpull z v) = J (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v)
  radius_pos : 0 < R
  δ : ℝ
  positive : 0 < δ
  small : δ < ε
  total_small : (((p:ℝ)+1)^2 + 1) * δ < ε
  metric_error : ∀ t ∈ Icc (-R) 0,
    metricDerivNormSupOn K p (g t) (F.S.metric t) (F.S.metric 0) ≤ δ
  mixed_error : MixedMetricBound g F.S.metric K R δ p
  complex_frame : ∀ z ∈ K, complexFrameSq (F.S.metric 0) Jpull L z ≤ δ^2
  complex_error : ∀ z ∈ K, ∀ v,
    Real.sqrt ((F.S.metric 0).inner z (Jpull z v - L z v) (Jpull z v - L z v)) ≤
      δ * Real.sqrt ((F.S.metric 0).inner z v v)

attribute [instance] ParabolicChart.top ParabolicChart.charts ParabolicChart.smooth
  ParabolicChart.sep ParabolicChart.sigma ParabolicChart.conn ParabolicChart.noncompact

open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

namespace ParabolicChart

omit [T2Space M] [SigmaCompactSpace M] in
theorem complex_hs {x : M} {R : ℝ} {p : ℕ} (c : ParabolicChart S J x κ R ε p)
    (z : c.X) (hz : z ∈ c.K) :
    Real.sqrt (complexFrameSq (c.F.S.metric 0) c.Jpull c.L z) ≤ c.δ :=
  Real.sqrt_le_iff.mpr ⟨c.positive.le,c.complex_frame z hz⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- In the chart, these are the actual time derivatives of the pullback
minus the model, evaluated on arbitrary fixed tangent vectors. The same
tensors satisfy the covariant estimates at every point of K. Even the
sum of the norms leaves room for the complex structure error. -/
theorem mixed_derivatives {x : M} {R : ℝ} {p : ℕ} (c : ParabolicChart S J x κ R ε p) :
    ∃ D : ℕ → ℝ → Tensor0SField (I := 𝓡 n) (M := c.X) (n := ∞) 2,
      (∀ q t, t ∈ Icc (-R) 0 → ∀ z ∈ c.U, ∀ v : Fin 2 → TangentSpace (𝓡 n) z,
        D q t z v = iteratedDerivWithin q (fun s =>
          (S.metric s).inner (c.φ z) (mfderiv (𝓡 n) (𝓡 n) c.φ z (v 0))
            (mfderiv (𝓡 n) (𝓡 n) c.φ z (v 1)) -
          (c.F.S.metric s).inner z (v 0) (v 1)) (Icc (-R) 0) t) ∧
      (∀ a ≤ p, ∀ q ≤ p, ∀ t ∈ Icc (-R) 0, ∀ z ∈ c.K,
        tensor02CovDerivNormWith (I := 𝓡 n) a (D q t) (c.F.S.metric t) (c.F.S.metric t) z ≤ c.δ) ∧
      ∀ t ∈ Icc (-R) 0, ∀ z ∈ c.K,
        (∑ a : Fin (p+1), ∑ q : Fin (p+1), tensor02CovDerivNormWith (I := 𝓡 n)
          a (D q t) (c.F.S.metric t) (c.F.S.metric t) z) + c.δ < ε := by
  obtain ⟨D,h0,hd,hb⟩ := c.mixed_error
  refine ⟨D,?_,hb,?_⟩
  case refine_2 =>
    intro t ht z hz
    apply lt_of_le_of_lt _ c.total_small
    rw [add_mul,one_mul]
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ ∑ _a : Fin (p+1), ∑ _q : Fin (p+1), c.δ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q _ =>
          hb a (Nat.le_of_lt_succ a.isLt) q (Nat.le_of_lt_succ q.isLt) t ht z hz
      _ = _ := by simp [sq,mul_assoc]
  intro q t ht z hz v
  refine (DifferentialGeometry.Analysis.iteratedDerivWithin_eq_of_hasDerivWithinAt
    (uniqueDiffOn_Icc (neg_neg_of_pos c.radius_pos)) _ (fun j s => D j s z v)
    ?_ ?_ q ht).symm
  · intro j s hs
    exact (tensor0SEvalCLM (I := 𝓡 n) (M := c.X) (x := z) v).hasFDerivAt.comp_hasDerivWithinAt
      s (hd j s hs z)
  · intro s hs
    dsimp only
    rw [h0]
    change _ = metricTensorField (c.g s) z v - metricTensorField (c.F.S.metric s) z v
    rw [metricTensorField_apply,metricTensorField_apply,c.metric s hs z hz]

end ParabolicChart

end Paper
end AncientKRF
end
