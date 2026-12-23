import FullKRF.PicBarrierDisk
import FullKRF.PicBarrierContinuity
import FullKRF.PicContinuity
import KRFRank.PairObservations

/-! # Compactness of simultaneous parabolic contact data on bounded disks -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

open Harnack
open DifferentialGeometry.Geometry.Metric.Family
local notation "Obs" => PairData (SmoothField Iₙ M)

def observe (F : AncientFlow Iₙ M) (B : Quad) (f : Fn) (r t : ℝ) (x : M)
    (u v : TangentSpace Iₙ x × TangentSpace Iₙ x) : Obs :=
  let G := F.S.metric t
  (t,sec G u v,test G B f u v,
    fun X => horizontal G B f u v (X x),
    fun X => (|cost G B f u v| + 2*|t-r|)*G.inner x (X x) (X x))

theorem observe_compact {S : Set M} (F : AncientFlow Iₙ M) (hS : IsCompact S)
    (B : Quad) (f : Fn) (L r a : ℝ) (hb : b < 0) :
    IsCompact (diskData F S a b L (observe F B f r)) := by
  apply disk_compact F hS hb
  intro p τ m U V W Z hτ hm ht hU hV hW hZ
  have hle (q) := (ht q).le
  have hR := sec_cont F hτ hm hle hU hV hW hZ
  have hB := (((read_cont (B 0) hm hU).add (read_cont (B 1) hm hV)).add
    (read_cont (B 2) hm hW)).add (read_cont (B 3) hm hZ)
  have hG := ((ip_cont F hτ hm hle hU hU).add (ip_cont F hτ hm hle hV hV)).add
    ((ip_cont F hτ hm hle hW hW).add (ip_cont F hτ hm hle hZ hZ))
  have hT := (hB.sub hG).sub (f.contMDiff.continuous.comp hm).continuousAt
  refine ContinuousAt.prodMk hτ.continuousAt (hR.prodMk (hT.prodMk (ContinuousAt.prodMk ?_ ?_)))
  · apply continuousAt_pi.mpr
    intro X
    have hd : ContinuousAt (fun q => mvfderiv (I := Iₙ) (f : M → ℝ) (m q) (X (m q))) p :=
      (Realization.contMDiffAt_mvfderiv_apply isOpen_univ (mem_univ (m p))
        f.contMDiff.contMDiffOn X.contMDiff.contMDiffOn).continuousAt.comp hm.continuousAt
    exact ((((read_diff F (B 0) X hτ hm ht hU).add (read_diff F (B 1) X hτ hm ht hV)).add
      (read_diff F (B 2) X hτ hm ht hW)).add (read_diff F (B 3) X hτ hm ht hZ)).sub hd
  apply continuousAt_pi.mpr
  intro X
  have hX : Slot Iₙ p m (fun q => X (m q)) := fun _ h => h X
  have hr := ((ric_cont F hτ hm hle hU hU).add (ric_cont F hτ hm hle hV hV)).add
    ((ric_cont F hτ hm hle hW hW).add (ric_cont F hτ hm hle hZ hZ))
  have hv := (((read_rate F (B 0) hτ hm ht hU).add (read_rate F (B 1) hτ hm ht hV)).add
    (read_rate F (B 2) hτ hm ht hW)).add (read_rate F (B 3) hτ hm ht hZ)
  have h₁ := F.onPast.smoothMetric.leviCivitaLaplacian_continuousOn
    (J := Iio 0) (Subset.rfl) isOpen_Iio.uniqueDiffOn f.contMDiff
  have h₂ := h₁.comp_continuous (hτ.prodMk hm) (fun q => ⟨ht q,mem_univ _⟩)
  have hq := ((((read_trace F (B 0) hτ hm ht hU).add (read_trace F (B 1) hτ hm ht hV)).add
    (read_trace F (B 2) hτ hm ht hW)).add (read_trace F (B 3) hτ hm ht hZ)).sub (h₂.continuousAt (x := p))
  have hc := (((continuousAt_const (y := (2:ℝ))).mul
    (hr.add (continuousAt_const (y := (n:ℝ))))).add hv).sub hq
  exact (hc.abs.add (continuousAt_const.mul (hτ.continuousAt.sub continuousAt_const).abs)).mul
    (ip_cont F hτ hm hle hX hX)

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
