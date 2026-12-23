import FullKRF.PicPerturb

/-! # Uniform control of moving Hermitian orthonormal pairs -/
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

open DifferentialGeometry.Geometry.Metric.Convergence
omit [SigmaCompactSpace M]
variable {H : SmoothRiemannianMetric (𝓡 n) M} {ε k : ℝ}

omit [T2Space M] in
theorem parts (h : mag H u = 1) : H.inner x u.1 u.1 ≤ 1 ∧ H.inner x u.2 u.2 ≤ 1 := by
  unfold mag at h
  constructor <;> linarith only [h,metric_inner_self_nonneg H x u.1,metric_inner_self_nonneg H x u.2]

theorem JetClose.magnitude (h : JetClose H G x ε) (hu : mag H u = 1) :
    1 - 8*ε ≤ mag G u ∧ mag G u ≤ 1 + 8*ε := by
  obtain ⟨h₁,h₂⟩ := parts hu
  have ha := abs_le.mp (h.inner h₁ h₁)
  have hb := abs_le.mp (h.inner h₂ h₂)
  unfold mag at hu ⊢
  constructor <;> linarith only [hu,ha,hb]

theorem JetClose.hermitian (h : JetClose H G x ε) (hu : Balanced H u v) :
    ‖bil G (starVec u) v‖ ≤ 16*ε := by
  obtain ⟨h₁,h₂⟩ := parts hu.first
  obtain ⟨h₃,h₄⟩ := parts hu.second
  have he := Complex.ext_iff.mp hu.perp
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [bil,starVec,map_neg,neg_apply,Complex.zero_re,Complex.zero_im] at he ⊢
  have hr := abs_le.mp (h.inner h₁ h₃)
  have hs := abs_le.mp (h.inner h₂ h₄)
  have ht := abs_le.mp (h.inner h₁ h₄)
  have hw := abs_le.mp (h.inner h₂ h₃)
  rw [show 16*ε = 8*ε + 8*ε by ring]
  exact add_le_add (abs_le.mpr (by constructor <;> linarith only [hr,hs,he.1]))
    (abs_le.mpr (by constructor <;> linarith only [ht,hw,he.2]))

theorem JetClose.rho_upper (h : JetClose H G x ε) (hg : RoundModel G k) (hu : mag H u = 1) :
    rho H u ≤ 1/2 + (4+1920*(n:ℝ))*ε := by
  obtain ⟨h₁,h₂⟩ := parts hu
  have hr := (abs_le.mp (h.ric h₁)).2
  have hs := (abs_le.mp (h.ric h₂)).2
  rw [hg.einstein] at hr hs
  have ht := (h.magnitude hu).2
  unfold mag at ht
  unfold rho
  linarith only [hr,hs,ht]

theorem JetClose.sec_lower (h : JetClose H G x ε) (hg : RoundModel G k) (hu : Balanced H u v) :
    sec G u v - 46336*ε ≤ sec H u v := by
  obtain ⟨h₁,h₂⟩ := parts hu.first
  obtain ⟨h₃,h₄⟩ := parts hu.second
  have hi : value (metricRm04 H x) u v - value (metricRm04 G x) u v ≤ 46336*ε := by
    simp only [value_real,combine,metricRm04_apply]
    have hh {a b c d : Tx} (ha : H.inner x a a ≤ 1) (hb : H.inner x b b ≤ 1)
        (hc : H.inner x c c ≤ 1) (hd : H.inner x d d ≤ 1) :=
      abs_le.mp (h.rm hg ha hb hc hd)
    have hp := hh h₁ h₃ h₁ h₃
    have hq := hh h₂ h₄ h₁ h₃
    have hr := hh h₁ h₃ h₂ h₄
    have hs := hh h₂ h₄ h₂ h₄
    have ht := hh h₁ h₄ h₁ h₄
    have hw := hh h₂ h₃ h₁ h₄
    have hy := hh h₁ h₄ h₂ h₃
    have hz := hh h₂ h₃ h₂ h₃
    simp only [metricRm04StandardAt_apply] at hp hq hr hs ht hw hy hz
    linarith only [hp.2,hq.1,hr.1,hs.2,ht.2,hw.2,hy.2,hz.2]
  rw [value_rm,value_rm] at hi
  linarith only [hi]

end Deform

end Isotropic

end Paper
end AncientKRF
end
