import FullKRF.PicOpen

/-! # The deformation reaches the Einstein endpoint on a compact slice -/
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

omit [SigmaCompactSpace M]

theorem floor.mono {r : ℝ} (h : floor G r) (hs : s ≤ r)
    (ht : ∀ y, 0 < metricScalarAt G y) : floor G s := by
  intro y a
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (ht y).le)
    (metric_inner_self_nonneg _ _ _)) (h y a)

theorem Inward.endpoint [NeZero n] (hi : Inward G)
    (hn : ∀ y, RealPropagation.RicNonneg G y) (ht : ∀ y, 0 < metricScalarAt G y)
    (hc : IsCompact (planes G)) (hm : ∃ r, floor G r ∧ ∃ y, ∃ a : TangentSpace Iₙ y,
      G.inner y a a = 1 ∧ ricciTensor G y a a = r * metricScalarAt G y)
    (h : Strict G 0) : Holds G (1/n) ∧ floor G (1/n) := by
  have hd : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have h0 : floor G 0 := by
    intro y a
    simpa only [zero_mul,metricRicciAt_apply_eq_ricciTensor] using hn y a
  let K := Icc 0 (1/(n:ℝ)) ∩ ({s | Holds G s} ∩ {s | floor G s})
  have hk : IsCompact K :=
    isCompact_Icc.inter_right ((closed_holds G).inter (closed_floor G))
  have hz : 0 ∈ K := ⟨⟨le_rfl,by positivity⟩,h.holds,h0⟩
  obtain ⟨s,⟨hs,hp,hr⟩,hmax⟩ := hk.exists_isMaxOn ⟨0,hz⟩ continuous_id.continuousOn
  rcases hs.2.eq_or_lt with he|hlt
  · exact he ▸ (show Holds G s ∧ floor G s from ⟨hp,hr⟩)
  have hb {q : ℝ} (hq : q < 1/(n:ℝ)) : (n:ℝ) * q < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hd).mp hq
  have hstrict : Strict G s := by
    rcases hs.1.eq_or_lt with he|hpos
    · rwa [← he]
    exact fun y _ _ h' => hi.strict hp hr hpos (hb hlt).le (ht y) (hn y) h'
  obtain ⟨q,hq,hp'⟩ := hstrict.extend hc hlt
  obtain ⟨r,hr',y,a,ha,he⟩ := hm
  have hq' := hi.raise hp' hr' (hb hq.2) (ht y) (hn y) a ha he
  exact False.elim (hq.1.not_ge (hmax (show q ∈ K from
    ⟨⟨hs.1.trans hq.1.le,hq.2.le⟩,hp',hr'.mono hq' ht⟩)))

end Deform

end Isotropic

end Paper
end AncientKRF
end
