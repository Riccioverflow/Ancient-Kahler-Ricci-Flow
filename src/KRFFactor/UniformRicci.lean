import KRFEternal.Transport
import KRFEternal.Models
import KRFSplitting.RicciNull
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Compact
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciLowerBound

/-! # Uniform transfer of Ricci positivity along a compact family of directions -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
variable [I.Boundaryless]

omit [I.Boundaryless] in
theorem uniform_positive_ricci [CompactSpace M]
    (hp : ∀ x, ∀ v : TangentSpace I x, v ≠ 0 → 0 < ricciTensor g x v v) :
    ∃ a > (0:ℝ), ∀ x v, a * g.inner x v v ≤ ricciTensor g x v v := by
  have ht (x : M) (v : TangentSpace I x) :
      tensorQuadraticForm (I := I) (M := M) (metricRicci g x) v = ricciTensor g x v v := by
    change metricRicciAt g x (fun _ : Fin 2 => v) = _
    rw [show (fun _ : Fin 2 => v) = vec2 (I := I) v v by funext i; fin_cases i <;> rfl,
      metricRicciAt_apply_eq_ricciTensor]
  obtain ⟨a,ha,he⟩ := tensor02_lower_on_of_positive_definite isCompact_univ g (metricRicci g)
    (fun x _ v hv => (hp x v hv).trans_eq (ht x v).symm)
  exact ⟨a,ha,fun x v => (he x (mem_univ x) v).trans_eq (ht x v)⟩

omit [I.Boundaryless] in
theorem metric_transfer {G : ℕ → SmoothRiemannianMetric I M}
    (hc : MetricCInfConvergenceOnCompacts G g g) {K : Set M} (hK : IsCompact K)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 →
      a * g.inner x v v ≤ ricciTensor g x v v → 0 < ricciTensor (G i) x v v := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let ε := min (1 / 2 : ℝ) (a / (240 * n + 1))
  have he : 0 < ε := by unfold ε; positivity
  have hb : 240 * n * ε < a := by
    have hl : ε ≤ a / (240 * n + 1) := min_le_right _ _
    have hm := (le_div_iff₀ (by positivity : 0 < 240 * n + 1)).mp hl
    linarith
  obtain ⟨N,hN⟩ := hc K hK 2 ε he
  filter_upwards [eventually_ge_atTop N] with i hi x hx v hv hl
  have hd := abs_ricci_difference_bound_of_small_metric_derivatives (G i) g x ε
    (min_le_left _ _) (fun k hk =>
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK hk (G i) g g hx).trans (hN i hi).le) v v
  rw [mul_assoc,Real.mul_self_sqrt (g.pos x v hv).le] at hd
  have hm := (mul_lt_mul_of_pos_right hb (g.pos x v hv)).trans_le hl
  change 240 * ↑(Module.finrank ℝ E) * ε * g.inner x v v < _ at hm
  linarith only [hm,(abs_le.mp hd).1]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [BoundarylessManifold I X]
  {h : SmoothRiemannianMetric I X} {U : TangentJ I X}

theorem positive_in_chart (hk : IsKahler h U) (hb : ∀ x, BKAt h U x)
    (φ : PartialDiffeomorph I I M X ∞) (O : TopologicalSpace.Opens M)
    (ho : (O : Set M) ⊆ φ.source)
    (he : ∀ x ∈ O, ∀ v w, g.inner x v w = h.inner (φ x)
      (mfderiv I I φ x v) (mfderiv I I φ x w))
    {x : M} (hx : x ∈ O) {v : TangentSpace I x} (hp : 0 < ricciTensor g x v v) :
    0 < ricciTensor h (φ x) (mfderiv I I φ x v) (mfderiv I I φ x v) := by
  have hn := ricci_nonneg hk _ (hb (φ x)) (mfderiv I I φ x v)
  rw [metricRicciAt_apply_eq_ricciTensor] at hn
  by_contra! hz
  have heq := (hk.ricci_null_iff _ (hb (φ x)) _).mp (le_antisymm hz hn)
  let e := smoothOrthoFrameBasis g x
  have hu (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    simp only [e,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  apply hp.ne'
  rw [← metricRicciAt_apply_eq_ricciTensor,← sectional_trace g x v e hu]
  apply Finset.sum_eq_zero
  intro i _
  exact (congrArg Neg.neg (tensor_local_pullback g h φ O ho he ⟨x,hx⟩ v (e i) v (e i))).trans
    (heq _ _ _)

end AncientKRF.Factor
end
