import FullKRF.FiniteKahler
import FullKRF.WindowVolume

/-! # Forming a pointed sequence from complete finite-time rescalings -/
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

/-- One controlled parabolic rescaling. The scalar bound is measured
on the terminal ball, with no condition outside that cylinder. -/
structure FiniteSample (n : ℕ) (κ C : ℝ) (i : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [smooth : IsManifold (𝓡 n) ∞ X]
  [sep : T2Space X]
  [sigma : SigmaCompactSpace X]
  [conn : ConnectedSpace X]
  S : SolutionFamily (I := 𝓡 n) (M := X)
  J : TangentJ (𝓡 n) X
  data : FiniteKahler S J κ
  p : X
  t : ℝ
  Q : ℝ
  pos : 0 < Q
  right : t ≤ 2
  left : 0 ≤ t + (-((i:ℝ)+2))/Q
  upper : ∀ s ∈ Icc (-(i:ℝ)) 0,
    ∀ y ∈ riemannianClosedBallOf ((parabolicSolution S t Q pos).metric 0) p i,
      (parabolicSolution S t Q pos).scalar s y ≤ C

attribute [instance] FiniteSample.top FiniteSample.charts FiniteSample.smooth
  FiniteSample.sep FiniteSample.sigma FiniteSample.conn

namespace FiniteSample
variable (P : FiniteSample.{u} n κ C i)

def rescaled := parabolicSolution P.S P.t P.Q P.pos

theorem time (hs : s ∈ Icc (-(i:ℝ)) 0) : P.t + s/P.Q ∈ Icc (0:ℝ) 2 := by
  refine ⟨P.left.trans (add_le_add_right (div_le_div_of_nonneg_right ?_ P.pos.le) _),
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 P.pos.le)).trans P.right⟩
  linarith [hs.1]

theorem nc (hs : s ∈ Icc (-(i:ℝ)) 0) : SliceNoncollapsed (P.rescaled.metric s) κ :=
  (noncollapse_scale_iff _ P.pos κ).mpr (P.data.nc _ (P.time hs))

theorem compact [NeZero n] (r : ℝ) :
    IsCompact (riemannianClosedBallOf (P.rescaled.metric 0) P.p r) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 P.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace P.X := Manifold.metrizableSpace (𝓡 n) P.X
  let : T3Space P.X := inferInstance
  exact ((P.data.complete _ (P.time (s := 0) ⟨by simp,le_rfl⟩)).scaleMetric _ P.pos).closedEBall_isCompact _ _

variable (D : ∀ i, FiniteSample.{u} n κ C i) (hC : 0 < C) [NeZero n]

def sequence : WindowSequence.{u} n κ where
  M i := (D i).X
  tb i := by
    let : IsManifold (𝓡 n) 1 (D i).X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
    infer_instance
  J i := (D i).J
  S i := (D i).rescaled
  point i := (D i).p
  solves i := (D i).data.zoom_solves (i := i) (D i).pos (D i).right (D i).left
  kahler i s hs := ((D i).data.kahler _ ((D i).time hs)).scale (D i).pos
  bk i s hs x := ((D i).data.bk _ ((D i).time hs) x).scale
    ((D i).data.kahler _ ((D i).time hs)) (D i).pos
  bound := C
  pos := hC
  upper i := (D i).upper
  compact R _ := Eventually.of_forall fun i => (D i).compact R
  positive := (D 0).data.positive
  volumeAt r a hr ha ha' := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r+a))] with i hi
    intro x hx
    apply ((D i).nc (s := 0) ⟨by simp,le_rfl⟩).volume x ha
    intro y hy
    have hy' : y ∈ riemannianClosedBallOf ((D i).rescaled.metric 0) (D i).p i := by
      refine (riemannianEDistOf_triangle _ _ x _).trans ((add_le_add hx
        (le_of_lt (show riemannianEDistOf ((D i).rescaled.metric 0) x y < ENNReal.ofReal a from hy))).trans ?_)
      rw [← ENNReal.ofReal_add hr.le ha.le]
      exact ENNReal.ofReal_le_ofReal hi
    exact ((D i).upper 0 ⟨by simp,le_rfl⟩ y hy').trans
      ((le_div_iff₀ (sq_pos_of_pos ha)).mpr (by linarith))

theorem noncollapsed : (sequence D hC).Noncollapsing := fun i _ hs => (D i).nc hs

end FiniteSample
end Paper
end AncientKRF
end
