import KRFRank.MetricFrame
import KRFRank.RadialInverse

/-! # Uniform comparison of coordinate vectors with the metric on a radial chart -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [CompleteSpace E] [CompactSpace M]
variable {s t a b : ℝ} {v : TangentSpace 𝓘(ℝ,E) x}

open EntropyRigidity

def chartLinear (φ : E → M) (z : E) : E →L[ℝ] E := mfderiv I₁ I₁ φ z

variable {φ : E → M}

omit [T2Space M] [CompleteSpace E] [CompactSpace M] in
theorem chart_comparison (h : RadialChart g x φ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (0:E), Comparable g (φ z) (chartLinear φ z) C := by
  let Q (z w : E) := g.inner (φ z) (chartLinear φ z w) (chartLinear φ z w)
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK := isCompact_sphere (0:E) 1
  have hc (w : E) : ContinuousAt (fun p : E × E => Q p.1 p.2) (0,w) := by
    have ht := ContMDiffAt.contMDiffAt_tangentMap (X := (⟨0,w⟩ : TangentBundle I₁ E))
      (m := ∞) h.smooth.self_of_nhds (by simp)
    have hi : ContinuousAt (fun p : E × E => (⟨p.1,p.2⟩ : TangentBundle I₁ E)) (0,w) :=
      (tangentBundleModelSpaceHomeomorph I₁).symm.continuous.continuousAt
    exact (continuous_metric_quadraticForm g).continuousAt.comp
      (ht.continuousAt.comp (f := fun p : E × E => (⟨p.1,p.2⟩ : TangentBundle I₁ E)) hi)
  have h₀ : ∀ᶠ r in 𝓝 (0:ℝ), ∀ w ∈ Metric.sphere (0:E) 1, r < Q 0 w ∧ r * Q 0 w < 1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hw
    have hp : 0 < Q 0 w := by
      apply g.pos
      intro hz
      have he : w = 0 := (h.mfderiv_zero w).symm.trans hz
      rw [he,norm_zero] at hw'
      exact zero_ne_one hw'
    have hq : ContinuousAt (fun p : ℝ × E => Q 0 p.2) (0,w) :=
      (hc w).comp (x := ((0:ℝ),w)) (f := fun p : ℝ × E => ((0:E),p.2)) (continuousAt_const.prodMk continuousAt_snd)
    exact (continuousAt_fst.eventually_lt hq hp).and
      ((continuousAt_fst.mul hq).eventually_lt continuousAt_const (by simp))
  obtain ⟨r,hr,hpos⟩ := ((h₀.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioi 0)).exists
  have hr' : 0 < r := hpos
  have hn : ∀ᶠ z in 𝓝 (0:E), ∀ w ∈ Metric.sphere (0:E) 1, r < Q z w ∧ r * Q z w < 1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    exact (continuousAt_const.eventually_lt (hc w) (hr w hw).1).and
      ((continuousAt_const.mul (hc w)).eventually_lt continuousAt_const (hr w hw).2)
  let C := max (max 1 (Rk:ℝ)) r⁻¹
  have hc' : r⁻¹ ≤ C := le_max_right _ _
  refine ⟨C,?_⟩
  filter_upwards [hn] with z hz
  have bounds (v : E) : ‖v‖^2 ≤ C * Q z v ∧ Q z v ≤ C * ‖v‖^2 := by
    by_cases hv : v = 0
    · subst v
      simp [Q]
    let w := ‖v‖⁻¹ • v
    have hv' := norm_pos_iff.mpr hv
    have hw : w ∈ Metric.sphere (0:E) 1 := by
      rw [Metric.mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm hv
    obtain ⟨hl,hu⟩ := hz w hw
    have h₁ : 1 ≤ C * Q z w := by
      calc
        _ = r⁻¹ * r := (inv_mul_cancel₀ hr'.ne').symm
        _ ≤ _ := mul_le_mul hc' hl.le hr'.le ((inv_pos.mpr hr').le.trans hc')
    have h₂ : Q z w ≤ C := (by
      rw [← one_div,le_div_iff₀ hr',mul_comm]
      exact hu.le : Q z w ≤ r⁻¹).trans hc'
    have he : Q z v = ‖v‖^2 * Q z w := by
      calc
        _ = Q z (‖v‖ • w) := by rw [show ‖v‖ • w = v from smul_inv_smul₀ hv'.ne' v]
        _ = _ := by simp only [Q,map_smul,smul_apply,smul_eq_mul]; ring
    rw [he]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖v‖)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
    fun v => (bounds v).1,fun v => (bounds v).2⟩


end AncientKRF.Soliton.Hamiltonian
end
