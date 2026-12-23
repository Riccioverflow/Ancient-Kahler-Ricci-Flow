import KRFRank.TestExistence

/-! # Horizontal derivatives of quadratic tests on the maximal set -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
variable {m : ℝ}

def maxDirections (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (m : ℝ) : Set TM :=
  unitVectors g ∩ {p | holOn g J p = m}

variable [CompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem Einstein.horizontal_support (he : Einstein g l) (hl : 0 < l)
    (hk : IsKahler g J) (hb : ∀ y, BKAt g J y) (hH : Continuous (holOn g J))
    (hm : ∀ p ∈ unitVectors g, holOn g J p ≤ m)
    {p : TM} (hp : p ∈ maxDirections g J m) (B : B₂) :
    ∃ q ∈ maxDirections g J m, formOn B p ≤ formOn B q ∧
      ∀ w, metricNabla0S g B q.proj (vec3 w q.2 q.2) = 0 := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨A,hA,hA'⟩ := form_global_bound g B
  obtain ⟨A',_,hA''⟩ := form_global_bound g (roughLap0SField g B)
  let C := max A A'
  have h₀ : 0 ≤ C := hA.trans (le_max_left _ _)
  have hC (q : TM) (hq : q ∈ unitVectors g) : formOn B q ≤ A := by
    have ht := hA' q.proj q.2
    rw [show g.inner q.proj q.2 q.2 = 1 from hq,mul_one] at ht
    exact (le_abs_self _).trans ht
  let D (X : SmoothField I M) (q : TM) := metricNabla0S g B q.proj (vec3 (X q.proj) q.2 q.2)
  let a := C + 4*C*l + 2*(Rk:ℝ)*((Rk:ℝ)+2)*(4*C)^2
  let L (X : SmoothField I M) (q : TM) := a * g.inner q.proj (X q.proj) (X q.proj)
  have hL (X) : Continuous (L X) := by
    have hq := continuous_metric_quadraticForm g
    exact continuous_const.mul (hq.comp (X.contMDiff.continuous.comp
      (FiberBundle.continuous_proj E (TangentSpace I))))
  have htest (K : ℝ) (hK : 0 < K) :
      ∃ q ∈ unitVectors g, formOn B p ≤ formOn B q ∧ K*(m-holOn g J q) ≤ 1 ∧
        ∀ X, K*(D X q)^2 ≤ L X q := by
    obtain ⟨ε,q,hq,ha,hb',hd⟩ := test_exists g J B hH hm hC (p := p) hp.1 hp.2 rfl hK
    refine ⟨q,hq.unit,ha,hb',fun X => ?_⟩
    refine hq.derivative hk (hb _) hc he hl hK.le hd h₀ ?_ ?_ (X q.proj)
    · intro w
      have hn : 0 ≤ g.inner q.proj w w := by
        by_cases hz : w = 0
        · simp [hz]
        exact (g.pos _ _ hz).le
      exact (hA' _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    have ht := hA'' q.proj q.2
    rw [hq.unit,mul_one] at ht
    exact ht.trans (le_max_right _ _)
  obtain ⟨q,hq,hu,hq',hD⟩ := compact_contact (compact_unitVectors g) hH
    (continuous_test_form B) D L (continuous_test_derivative g B) hL hm htest
  refine ⟨q,⟨hq,hq'⟩,hu,fun w => ?_⟩
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) q.proj w
  rw [← hX]
  exact hD X


end AncientKRF.TwoPlanes
end
