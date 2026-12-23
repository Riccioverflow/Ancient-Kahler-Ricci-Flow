import KRFRank.CriticalValues
import KRFRank.WeightKernel

/-! # Characterizing the isolated critical points of a compact soliton -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)

theorem isolated_iff_kernel (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0) :
    (∀ᶠ x in 𝓝 p, gradFun g f x = 0 → x = p) ↔
      ∀ v : TangentSpace I₁ p, Weight g p v 0 → v = 0 := by
  obtain ⟨e,he⟩ := linear_chart hc hk hs hp
  constructor
  · intro h v hv
    have h₀ := e.open_source.mem_nhds he.origin
    have ht : Tendsto e (𝓝 (0:E)) (𝓝 p) := by
      have hl := (e.contMDiffOn_toFun.contMDiffAt h₀).continuousAt.tendsto
      rw [he.center] at hl
      exact hl
    have hl : Tendsto (fun t : ℝ => t • (v:E)) (𝓝[>] (0:ℝ)) (𝓝 (0:E)) := by
      have hc : Continuous (fun t : ℝ => t • (v:E)) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hc.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t,ht',hts,hp'⟩ :=
      ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
        (hl.eventually ((show ∀ᶠ z in 𝓝 (0:E), z ∈ e.source from h₀).and
          (ht.eventually h)))).exists
    have hz : Weight g p (t • v) 0 := by
      unfold Weight at *
      rw [map_smul,hv,smul_comm]
    have hy := hp' ((he.fixed_iff hts).mpr ((fixed_vector_iff hk hs hp (t • v)).mpr hz))
    have hq : t • (v:E) = 0 :=
      (e.left_inv hts).symm.trans ((congrArg e.symm (hy.trans he.center.symm)).trans
        (e.left_inv he.origin))
    exact (smul_eq_zero.mp hq).resolve_left ht'.ne'
  intro h
  have hx : p ∈ e.target := by rw [← he.center]; exact e.map_source he.origin
  filter_upwards [e.open_target.mem_nhds hx] with x hx'
  obtain ⟨v,hv,rfl⟩ : ∃ v ∈ e.source, e v = x := ⟨_,e.map_target hx',e.right_inv hx'⟩
  intro hz
  have hh : v = 0 := h v ((fixed_vector_iff hk hs hp v).mp ((he.fixed_iff hv).mp hz))
  rw [hh,he.center]

theorem WeightFrame.isolated_iff (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {e : Module.Basis (Fin 4) ℝ (TangentSpace I₁ p)} {a b : ℝ} (hw : WeightFrame g p e a b) :
    (∀ᶠ x in 𝓝 p, gradFun g f x = 0 → x = p) ↔ a ≠ 0 ∧ b ≠ 0 :=
  (isolated_iff_kernel hc hk hs hp).trans hw.zero_iff

end AncientKRF.Soliton
end
