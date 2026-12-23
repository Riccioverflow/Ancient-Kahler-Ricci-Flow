import KRFRank.AdaptedProduct
import KRFRank.UniformGerms

/-! # The two transported corners together give a local isometry -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.TwoPlanes
open AncientKRF.Symmetry
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {hn : IsMetricNorm (I := 𝓘(ℝ,E)) g}

  {ρ : ℝ} {p q : M} {e e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}
local notation "I₁" => 𝓘(ℝ,E)

variable (D : TangentReflection g) {c : ℝ}

local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
namespace TangentReflection
omit [T2Space (TangentBundle 𝓘(ℝ,E) M)]

open Rectangles
variable {r : ℝ} {m : M → M → M}

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
variable {D} {F : M × M → M × M} {a : M × M → M} {z : M × M}

omit [FiniteDimensional ℝ E] in
theorem Adapted.slide (h : D.Adapted c r m) {f : M → M} (ha : ContMDiffAt I₂ I₁ ∞ a z)
    (s : Slide r m (a z) f) :
    ContMDiffAt I₂ I₁ ∞ (f ∘ a) z ∧ ∀ v : TangentSpace I₂ z,
      D.block c (f ∘ a) z v = D.block c a z v := by
  induction s with
  | start =>
    obtain ⟨hs,hb⟩ := h.jets (k := fun _ => a z) ha contMDiffAt_const
      (by rw [dist_self]; exact h.law.pos)
    exact ⟨hs,fun v => (hb v).1⟩
  | @step f s q hq hv ih =>
    obtain ⟨hs,hb⟩ := h.jets (k := fun _ => q) ih.1 contMDiffAt_const hq
    exact ⟨hs,fun v => (hb v).1.trans (ih.2 v)⟩

omit [CompleteSpace E] in
omit [FiniteDimensional ℝ E] in
theorem Adapted.cross (h : D.Adapted c r m) (hd : D.Orthogonal) (hc : c*c = 1)
    (ha : Corner r m z a) : D.Cross c z a := by
  obtain ⟨f,k,hf,hk,he,hh⟩ := ha
  obtain ⟨hs,hb⟩ := h.slide (z := z) (a := Prod.fst) contMDiffAt_fst hf
  obtain ⟨hs',hb'⟩ := h.swap.slide (z := z) (a := Prod.snd) contMDiffAt_snd hk
  obtain ⟨hu,hv⟩ := h.jets hs hs' (by simpa only [Function.comp_apply,he,dist_self] using h.law.pos)
  refine ⟨hu.congr_of_eventuallyEq hh,fun v => ?_⟩
  have e₁ := (D.block_congr hh c v).trans ((hv v).1.trans (hb v))
  have e₂ := (D.block_congr hh (-c) v).trans ((hv v).2.trans (hb' v))
  rw [block,block,mfderiv_fst] at e₁
  rw [block,block,mfderiv_snd] at e₂
  exact (D.project_norm hd hc _ _).symm.trans (congrArg₂ (· + ·) e₁ e₂)

omit [CompleteSpace E] in
theorem Adapted.isometry (h : D.Adapted c r m) (hd : D.Orthogonal) (hc : c*c = 1)
    {U : Set (M × M)} (ho : IsOpen U) (hF : ∀ z ∈ U, Pair r m z F) :
    ∀ z ∈ U, IsoAt (g.prod g) z F :=
  D.cross_iso hd hc ho (a := Prod.fst ∘ F) (b := Prod.snd ∘ F)
    (fun z hz => h.cross hd hc (hF z hz).1)
    (fun z hz => h.swap.cross hd (by rw [neg_mul_neg,hc]) (hF z hz).2)

theorem Adapted.extension (h : D.Adapted c r m) (hd : D.Orthogonal) (hc : c*c = 1) :
    Continuation.UniformExtension (r/4) (Pair r m) := by
  refine ⟨by linarith [h.law.pos],fun hf he => hf.congr he,fun hf => hf.extend h.law,?_⟩
  intro U ho hu x hx a b ha hb he
  exact rigid_open ho hu hx (h.isometry hd hc ho ha) (h.isometry hd hc ho hb)
    he.eq_of_nhds he.mfderiv_eq

theorem Adapted.global [SimplyConnectedSpace M] (h : D.Adapted c r m)
    (hd : D.Orthogonal) (hc : c*c = 1) (p : M) :
    ∃ F : M × M → M × M, (fun z => (m z.1 z.2,m z.2 z.1)) =ᶠ[𝓝 (p,p)] F ∧
      (∀ z, Pair r m z F) ∧ ∀ z, IsoAt (g.prod g) z F := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : SimplyConnectedSpace (M × M) := simply_square
  obtain ⟨F,he,hF⟩ := (h.extension hd hc).global (Pair.start h.law p)
  exact ⟨F,he,hF,fun z => h.isometry hd hc isOpen_univ (fun y _ => hF y) z trivial⟩

end TangentReflection
end AncientKRF.TwoPlanes
end
