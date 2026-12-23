import KRFSlope.Segment

/-! # A uniform first derivative estimate at the moving centers. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.TimeInterval
open FiberMetric Curvature.Bounds

namespace AncientKRF
namespace Slope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

local notation "N" => Module.finrank ℝ E

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "vel" => fun (γ : ℝ → M) (s : ℝ) => mfderiv 𝓘(ℝ,ℝ) I γ s 1


open Harnack Harnack.Minimum Harnack.Steady
open DifferentialGeometry.Geometry.Operator

def Lower (g : SmoothRiemannianMetric I M) (x : M) (a : ℝ) : Prop :=
  ∀ v : TangentSpace I x, a * g.inner x v v ≤ ricciTensor g x v v

variable [ConnectedSpace M] [T2Space (TangentBundle I M)]
  {p : M} {h : EternalKappaSolution S J κ}

/-- A fixed positive Ricci lower bound at a distant point forces a uniform
positive scalar time derivative there. The time slice may vary. -/
theorem growth (d : Steady.Reduction S h p) {a : ℝ} (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      1 ≤ (riemannianEDistOf (S.metric t) p x).toReal → Lower (S.metric t) x a →
      η ≤ deriv (fun s => S.scalar s x) t := by
  obtain ⟨C,hc,hC⟩ := uniform_ric h
  obtain ⟨δ,hδ,hs⟩ := slope hc ha
  refine ⟨2*(a*δ^2), by positivity, ?_⟩
  intro t ht x hr hl
  obtain ⟨γ,L,hL,hx,hp,hγ,hg,hu⟩ := segment (h.complete t) x p hr
  obtain ⟨f,hf,hv⟩ := d.gradient t
  let F (s : ℝ) := ricciTensor (S.metric t) (γ s) (vel γ s) (vel γ s)
  let u := (f : M → ℝ) ∘ γ
  have du : ContDiff ℝ 2 u :=
    (contMDiff_iff_contDiff.mp (f.contMDiff.comp hγ)).of_le (by decide)
  have dd (s : ℝ) : deriv (deriv u) s = - F s := by
    change (deriv^[2] ((f : M → ℝ) ∘ γ)) s = _
    rw [Comparison.Hessian.deriv2_comp_geo_at (S.metric t) f.contMDiff hγ (hg s),hess_eq hf]
  have nn (s : ℝ) : 0 ≤ F s := by
    unfold F
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact ricci_nonneg (h.kahler t) _ (h.bk t _) _
  have der (s : ℝ) : deriv u s =
      (S.metric t).inner (γ s) (vector S t (γ s)) (vel γ s) := by
    unfold u
    rw [Comparison.Hessian.deriv_comp_eq_inner_grad_velocity (S.metric t) f.contMDiff hγ s,hv]
  have zs : vector S t (γ L) = 0 := by rw [hp]; exact (d.fixed t ht).2
  have hz : deriv u L = 0 := by rw [der,zs,map_zero]; rfl
  have ha' : Lower (S.metric t) (γ 0) a := hx.symm ▸ hl
  have h0 : a ≤ F 0 := by
    have H := ha' (vel γ 0)
    rw [hu,mul_one] at H
    exact H
  have q := hs u F L hL du dd nn (ric_speed hγ hg hu (hC t)) h0 hz
  rw [der] at q
  have v := test _ _ (hu 0) hδ q
  rw [hx] at v
  rw [d.time]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left v ha.le).trans (hl _)) (by norm_num)

end Slope
end AncientKRF
