import FullKRF.ObcSign
import FullKRF.ObcWindow
import KRFRank.PairContinuous
import KRFRank.PairRangeOver

/-! # Continuity of the first-contact test in the two tangent variables and in time -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


open Filter Set Harnack.Local
open scoped Topology
variable [I.Boundaryless] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M]
  {F : AncientFlow I M} {o : M} {a b t : ℝ} {W : ℝ → M → ℝ} {U : Set M} {d : ℝ → ℝ}
local notation "gₜ" => F.S.metric t

theorem gauge_cont {P : Type*} [TopologicalSpace P] {τ : P → ℝ} {m : P → M} {p : P}
    {Z V : ∀ q, TangentSpace I (m q)}
    (hk : F.Kahler J) (h : WindowData F.S a b o W U) (hd : Continuous d)
    (hτ : Continuous τ) (hm : Continuous m) (ht : ∀ q, τ q < 0)
    (hZ : Slot I p m Z) (hV : Slot I p m V) :
    ContinuousAt (fun q => gauge (F.S.metric (τ q)) J (W (τ q) (m q)) (d (τ q)) (Z q) (V q)) p := by
  have hn (q) := (ht q).le
  have hu := ip_cont F hτ hm hn hZ hZ
  have hv := ip_cont F hτ hm hn hV hV
  have hz := ip_cont F hτ hm hn hV hZ
  have hj := ip_cont F hτ hm hn hV (hZ.rotate (hk 0 le_rfl))
  have ho := (hz.pow 2).add (hj.pow 2)
  have hb := (bisec_cont F hk hτ hm hn hZ hV).add
    ((hd.comp hτ).continuousAt.mul ((hu.mul hv).add ho))
  have hw : ContinuousAt (fun q => W (τ q) (m q)) p :=
    (h.cont _ (ht p) _).comp (f := fun q => (τ q,m q)) (hτ.prodMk hm).continuousAt
  exact hb.max ((hw.mul hb).add (continuousAt_const.mul ho))

theorem gauge_time (hk : F.Kahler J) (h : WindowData F.S a b o W U)
    (hd : Continuous d) (ht : t < 0) (u v : Vx) :
    ContinuousAt (fun s => gauge (F.S.metric s) J (W s x) (d s) u v) t := by
  let τ := fun s => min s (t/2)
  have hτ : Continuous τ := continuous_id.min continuous_const
  have hn (s) : τ s < 0 := (min_le_right _ _).trans_lt (by linarith)
  have hc := gauge_cont hk h hd hτ continuous_const hn (slot_const t x u) (slot_const t x v)
  apply hc.congr
  filter_upwards [Iic_mem_nhds (by linarith : t < t/2)] with s hs
  simp only [τ,min_eq_left (show s ≤ t/2 from hs)]

end AncientKRF.Paper.Orthogonal
end
