import KRFRank.BarrierContact
import KRFRank.BarrierSupport
import KRFRank.BarrierConfinement
import KRFPropagation.First

/-! # Comparison from the infinite past for a linear scalar equation -/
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

namespace ParabolicComparison
open Harnack hiding clock
open Harnack.Height Harnack.Jets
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
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

open Propagation

variable {K D P ε : ℝ} {m : ℕ}

variable [SigmaCompactSpace M] [ConnectedSpace M] {F : AncientFlow I M} {o : M}

variable [NeZero (Module.finrank ℝ E)] {a b η : ℝ} {Q : ℝ → M → ℝ}


theorem dominated (h : F.KappaSolution J κ) (k : Cap F K)
    (p : Parameters K (penalty (Module.finrank ℝ E) K) m D ε) (o : M)
    (hb : b < 0)
    (hr : ∀ s ≤ b, ∀ y, clock s ^ 2 * F.S.scalar s y ≤
      5/4 + 2^m * rate (ratio D (radius F.S o) s y))
    (hq : ∀ s < 0, ∀ y, Q s y ≤ (F.S.scalar s y)^2)
    (hc : ∀ s < 0, ∀ y, ContinuousAt (fun p : ℝ × M => Q p.1 p.2) (s,y))
    (hj : ∀ s < 0, ∀ y, ScalarJet F.S s y Q (F.S.scalar s y * Q s y)) (he : 0 < η)
    (x : M) : Q b x < η * barrier m D (radius F.S o) b x := by
  obtain ⟨a,ha,hk⟩ := early K hb he
  let d := radius F.S o
  let w := fun s y => 1 + Q s y - η * barrier m D d s y
  have hq' (s) (hs : s ≤ b) (y) : Q s y ≤ (K^2 / clock s ^ 2)^2 :=
    (hq s (hs.trans_lt hb) y).trans (pow_le_pow_left₀
      (h.curvature (hs.trans hb.le) y).1 (k s (hs.trans hb.le) y) 2)
  have hw (s) (hs : s ∈ Icc a b) (y) :
      ContinuousAt (fun u : ℝ × M => w u.1 u.2) (s,y) :=
    (continuousAt_const.add (hc _ (hs.2.trans_lt hb) _)).sub
      (continuousAt_const.mul (barrier_cont F o y p.positive (hs.2.trans_lt hb) m))
  have hi (y) : w a y < 1 := by
    by_contra! h'
    have h₁ := at_contact (ha.trans hb.le) he (hq' a ha y)
      (m := m) (D := D) (d := d) (by unfold w at h'; linarith)
    exact hk.not_ge ((le_mul_of_one_le_right (mul_pos he (clock_pos (ha.trans hb.le))).le
      (one_le_pow₀ (one_le _))).trans h₁)
  by_contra! h'
  obtain ⟨t,ht,y,hy,hm⟩ := first_level w hw hi
    ((F.complete b hb.le).closedEBall_isCompact o ((K^4/η+1)*(D*clock a)))
    (by
      intro s hs z hz
      have bound := confined (hs.2.trans hb.le) hs.1 p.positive he (hq' s hs.2 z)
        (m := m) (d := d) (by unfold w at hz; linarith)
      have bb := (distance_mono h o z hs.2 hb.le).trans bound
      exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal bb))
    ⟨b,⟨ha,le_rfl⟩,x,by unfold w d; linarith⟩
  have ht' := ht.2.trans_lt hb
  obtain ⟨f,v,u⟩ := upper h k p o ht' y
  refine no_contact p ht' ht.1 he u (hr _ ht.2 y) (hj t ht' y) ?_ ?_
  · unfold w d at hy
    linarith only [hy]
  · intro s hs z
    have hw' := hm s hs z
    unfold w d at hw'
    linarith only [hw']

end ParabolicComparison
end AncientKRF
end
