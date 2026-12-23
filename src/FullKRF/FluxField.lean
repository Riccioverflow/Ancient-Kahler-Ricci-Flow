import FullKRF.FluxSlots

/-! # The globally defined smooth flux vector field -/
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


def current (k : IsKahler G J) (hd : 2*l = n) (H : SmoothRiemannianMetric (𝓡 d) N)
    (K : TangentJ (𝓡 d) N) (f : M → N) (w : ∀ z, TangentSpace (𝓡 d) (f z)) (x : M) :
    TangentSpace (𝓡 n) x :=
  flux (power (form H K (f x)) l) (mfderiv (𝓡 n) (𝓡 d) f x).toLinearMap (w x)
    (form_power_frame k x hd).choose

omit [T2Space M] [T2Space N] in
theorem current_frame (k : IsKahler G J) (hd : 2*l = n) (H : SmoothRiemannianMetric (𝓡 d) N)
    (K : TangentJ (𝓡 d) N) (f : M → N) (w : ∀ z, TangentSpace (𝓡 d) (f z))
    (U : Slot l → SmoothField (𝓡 n) M) (x : M) :
    volumeFrame G J U x • current k hd H K f w x =
      ∑ i, coefficient U H K f w i x • U i x := by
  refine (flux_change (power (form H K (f x)) l) (mfderiv (𝓡 n) (𝓡 d) f x).toLinearMap (w x)
    (power (form G J x) l) _ (form_power_frame k x hd).choose_spec.2 (fun i => U i x)).symm.trans ?_
  unfold flux
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun j => displaced U f w i j x) =
      update (fun j => push (n := d) (𝓡 n) f (U j) x) i (w x) :=
    comp_update (fun q : ∀ z, TangentSpace (𝓡 d) (f z) => q x)
      (fun j => push (n := d) (𝓡 n) f (U j)) i w
  rw [coefficient,he]
  rfl

theorem current_smooth (k : IsKahler G J) (hd : 2*l = n) (h : IsKahler H K)
    (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) (hw : Along (n := d) (𝓡 n) f w) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% (current k hd H K f w)) := by
  intro x
  obtain ⟨U,_,hv,_⟩ := normal_frame k hd x
  have hβ := volumeFrame_smooth k U
  have hp : volumeFrame G J U x ≠ 0 := by rw [hv]; exact one_ne_zero
  have hs : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (T% (fun z => ∑ i, coefficient U H K f w i z • U i z)) :=
    .sum_section (fun i _ => (coefficient_smooth U h hf hw i).smul_section (U i).contMDiff)
  apply (((hβ x).inv₀ hp).smul_section (hs x)).congr_of_eventuallyEq
  filter_upwards [hβ.continuous.continuousAt.eventually_ne hp] with z hz
  change (⟨z,current k hd H K f w z⟩ : TangentBundle (𝓡 n) M) =
    ⟨z,(volumeFrame G J U z)⁻¹ • ∑ i, coefficient U H K f w i z • U i z⟩
  rw [← current_frame k hd,inv_smul_smul₀ hz]

def fluxField (k : IsKahler G J) (hd : 2*l = n) (h : IsKahler H K)
    (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) (hw : Along (n := d) (𝓡 n) f w) :
    SmoothField (𝓡 n) M :=
  ⟨current k hd H K f w,current_smooth k hd h hf hw⟩

end FormPower

end Paper
end AncientKRF
end
