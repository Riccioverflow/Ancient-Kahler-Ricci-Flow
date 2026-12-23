import KRFRank.RemainderSign

/-! # A cubic test with prescribed zero at the opposite isolated extremum -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {σ : ℝ}
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ} {S : Finset M} {V : Set M}
variable [CompactSpace M]

def endpointTest (d δ s : ℝ) :=
  (s-2-d)^2 * (s-2+2*d) / 6 + δ * (4*d^2 - (s-2)^2) / 2

theorem endpointTest_first (d δ : ℝ) :
    deriv (endpointTest d δ) = fun s => ((s-2)^2 - d^2) / 2 - δ*(s-2) := by
  funext s
  have h := (hasDerivAt_id' s).sub_const (2:ℝ)
  have h₁ := ((((h.sub_const d).pow 2).mul (h.add_const (2*d))).div_const 6)
  have h₂ := (((h.pow 2).const_sub (4*d^2)).const_mul δ).div_const 2
  refine (h₁.add h₂).deriv.trans ?_
  simp only [Pi.pow_apply]
  ring

theorem endpointTest_second (d δ : ℝ) :
    deriv (deriv (endpointTest d δ)) = fun s => s-2-δ := by
  rw [endpointTest_first]
  funext s
  have h := (hasDerivAt_id' s).sub_const (2:ℝ)
  refine ((((h.pow 2).sub_const (d^2)).div_const 2).sub (h.const_mul δ)).deriv.trans ?_
  ring

theorem endpointTest_sign {s d δ : ℝ} (hd : d ≠ 0) (hδ : 0 < δ)
    (hs : s-2 = d ∨ (0 < d ∧ s-2 = -d)) :
    0 < endpointTest d δ s ∧ 0 < deriv (endpointTest d δ) s * (2 - s) := by
  rw [endpointTest_first,show 2-s = -(s-2) by ring]
  dsimp only [endpointTest]
  rcases hs with he|⟨h,he⟩
  · rw [he]
    constructor
    · convert (show 0 < 3 * δ * d^2 / 2 by positivity) using 1
      ring
    convert (show 0 < δ * d^2 by positivity) using 1
    ring
  rw [he]
  constructor
  · convert (show 0 < 2*d^3/3 + 3 * δ * d^2 / 2 by positivity) using 1
    ring
  convert (show 0 < δ * d^2 by positivity) using 1
  ring

variable [ConnectedSpace M]

theorem CriticalData.endpoint_obstruction (h : CriticalData g J f S)
    (hf : ∃ x y, f x ≠ f y) {d : ℝ} (hd : d ≠ 0)
    (hl : ∀ p, gradFun g f p = 0 → hessianProduct g p = 0 →
      f p-2 = d ∨ (0 < d ∧ f p-2 = -d))
    (hi : ∀ p ∈ S, f p-2 = -2*d) : False := by
  have hm := first_moment_pos h.soliton h.normalized hf
  rw [finrank_euclideanSpace_fin] at hm
  norm_num at hm
  have ht : Continuous (fun δ : ℝ => (∫ x, f x - 2 ∂μg g) - (μg g).real univ * δ) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < (∫ x, f x - 2 ∂μg g) - (μg g).real univ * δ :=
    (ht.continuousAt.eventually (Ioi_mem_nhds (by simpa using hm))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hp,hδ⟩ := (hh.and (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioi 0)).exists
  have hφ : ContDiff ℝ ∞ (endpointTest d δ) := by unfold endpointTest; fun_prop
  have hr := h.test_le hφ (fun p hp hz => endpointTest_sign hd hδ (hl p hp hz))
  have hz : ∑ x ∈ S, residue (endpointTest d δ) g f x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have h₀ : endpointTest d δ (f x) = 0 := by
      unfold endpointTest
      rw [hi x hx]
      ring
    rw [residue,h₀,mul_zero,zero_div,mul_zero]
  have hi₁ : Integrable (fun x => f x - 2) (μg g) := int_of_cont g (f.contMDiff.continuous.sub (continuous_const (y := (2:ℝ))))
  have hi₂ := int_of_cont g (continuous_const (y := δ))
  rw [remainder,hz,sub_zero,endpointTest_second] at hr
  dsimp only at hr
  rw [integral_sub hi₁ hi₂,
    integral_const,smul_eq_mul] at hr
  exact hp.not_ge hr

end AncientKRF.Soliton
end
