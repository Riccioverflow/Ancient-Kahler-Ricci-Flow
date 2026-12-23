import FullKRF.MixedAxes
import FullKRF.PowerPullback
import FullKRF.FluxDivergence

/-! # Smoothness of the pullback density in both variables -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}
omit [SigmaCompactSpace M]
attribute [local instance] localTwo localOne
variable {w : ∀ z, TangentSpace (𝓡 d) (f z)} {x : M}
open Function

open DifferentialGeometry.Geometry.VectorField
variable {A : ℝ × M → N}


def profile (k : IsKahler G J) (hd : 2*l = n) (H : SmoothRiemannianMetric (𝓡 d) N)
    (K : TangentJ (𝓡 d) N) (A : ℝ × M → N) (q : ℝ × M) : ℝ :=
  density k hd q.2 (pull (n := n) H K (fun z => A (q.1,z)) q.2)

def frameValue (U : Slot l → SmoothField (𝓡 n) M) (H : SmoothRiemannianMetric (𝓡 d) N)
    (K : TangentJ (𝓡 d) N) (A : ℝ × M → N) (q : ℝ × M) :=
  power (form H K (A q)) l (fun i => push (n := d) ((𝓘(ℝ)).prod (𝓡 n)) A (spaceAxis (U i)) q)

omit [T2Space M] [T2Space N] in
theorem frame_profile (U : Slot l → SmoothField (𝓡 n) M)
    (k : IsKahler G J) (hd : 2*l = n) (H : SmoothRiemannianMetric (𝓡 d) N)
    (K : TangentJ (𝓡 d) N) (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) (q : ℝ × M) :
    frameValue U H K A q = profile k hd H K A q * volumeFrame G J U q.2 := by
  rw [profile,volumeFrame,← density_eval k hd,pull]
  rw [power_pull,frameValue]
  exact congrArg (power (form H K (A q)) l) (funext fun i => (push_slice hA (U i) q.1 q.2).symm)

omit [T2Space M] in
theorem frameValue_smooth (U : Slot l → SmoothField (𝓡 n) M)
    (h : IsKahler H K) (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) :
    ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞ (frameValue U H K A) :=
  smooth_power_along (u := fun i => push (n := d) ((𝓘(ℝ)).prod (𝓡 n)) A (spaceAxis (U i)))
    (fun i => push_along hA (spaceAxis (U i))) h hA

theorem profile_smooth (k : IsKahler G J) (hd : 2*l = n)
    (h : IsKahler H K) (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) :
    ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞ (profile k hd H K A) := by
  intro q
  obtain ⟨U,_,hv,_⟩ := normal_frame k hd q.2
  have hs : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞ (fun p : ℝ × M => volumeFrame G J U p.2) :=
    (volumeFrame_smooth k U).comp contMDiff_snd
  have hp : volumeFrame G J U q.2 ≠ 0 := by rw [hv]; exact one_ne_zero
  apply (((frameValue_smooth U h hA) q).mul ((hs q).inv₀ hp)).congr_of_eventuallyEq
  filter_upwards [hs.continuous.continuousAt.eventually_ne hp] with p hne
  rw [Pi.mul_apply,frame_profile U k hd H K hA p,mul_inv_cancel_right₀ hne]

end FormPower

end Paper
end AncientKRF
end
