import KRFRank.TopTraceGap
import KRFRank.ComplexFixedFrame

/-! # Complex fixed frames from returning weight spaces -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]



omit [NeZero n] in
theorem StrictShrinker.zero_frame (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (t : ℝ) : ComplexFixedFrame G J (action h.kahler f t) x
      (Fin (Module.finrank ℝ (weightSpace G x 0))) := by
  let W := weightSpace G x 0
  obtain ⟨d,hd⟩ := orthogonal_family G W.subtype Subtype.val_injective
  have hs (v : Tw x) (hv : Weight G x v 0) :
      (mfderiv I₁ I₁ (action h.kahler f t) x v : Eu) = (v:Eu) := by
    rw [hv.linearization h.kahler h.soliton hx,zero_mul,Real.cos_zero,Real.sin_zero,
      one_smul,zero_smul,add_zero]
  exact ⟨fun i => (d i).val,hd,fun i => ⟨hs _ (weight_mem.mp (d i).property),
    hs _ ((weight_mem.mp (d i).property).rotate h.kahler)⟩⟩

omit [NeZero n] in
theorem StrictShrinker.pair_frame (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (ha : a ≠ 0) (ht : Real.cos (a*t) = 1) :
    ComplexFixedFrame G J (action h.kahler f t) x
      (Fin (Module.finrank ℝ (weightSpace G x a) + Module.finrank ℝ (weightSpace G x 0))) := by
  have hi : weightSpace G x a ⊓ weightSpace G x 0 = ⊥ := by
    apply eq_bot_iff.mpr
    rintro w ⟨hw,hw'⟩
    have he := Newton.shift_weight (weight_mem.mp hw)
    rw [Newton.shift_weight (weight_mem.mp hw'),zero_smul] at he
    exact (smul_eq_zero.mp he.symm).resolve_left ha
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,hi,finrank_bot,add_zero]
  let W := weightSpace G x a ⊔ weightSpace G x 0
  obtain ⟨d,hd⟩ := orthogonal_family G W.subtype Subtype.val_injective
  let V := returnSpace (action h.kahler f t) x
  have hs {b} (hb : Real.cos (b*t) = 1) {v : Tw x} (hv : Weight G x v b) : v ∈ V := by
    have hh := Real.sin_sq_add_cos_sq (b*t)
    rw [hb] at hh
    have hz : Real.sin (b*t) = 0 := by nlinarith
    rw [show V = returnSpace (action h.kahler f t) x from rfl,mem_returnSpace,
      hv.linearization h.kahler h.soliton hx,hb,hz,one_smul,zero_smul,add_zero]
  have h₀ : Real.cos (0*t) = 1 := by rw [zero_mul,Real.cos_zero]
  refine ⟨fun i => (d i).val,hd,fun i => ?_⟩
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp (d i).property
  have h₁ : Weight G x v a := weight_mem.mp hv
  have h₂ : Weight G x w 0 := weight_mem.mp hw
  change (d i).val ∈ V ∧ J x (d i).val ∈ V
  rw [← he,map_add]
  exact ⟨V.add_mem (hs ht h₁) (hs h₀ h₂),
    V.add_mem (hs ht (h₁.rotate h.kahler)) (hs h₀ (h₂.rotate h.kahler))⟩



end Soliton
end AncientKRF
end
