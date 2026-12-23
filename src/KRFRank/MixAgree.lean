import KRFRank.MixExchange
import KRFRank.MixDiagonal
import DifferentialGeometry.Geometry.Metric.BallConnected

/-! # The local product operation is independent of its normal chart -/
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

omit [CompleteSpace E] in
theorem exchange_deriv (h : D.Parallel) (he : Normal hn ρ p e)
    (c : ℝ) {x : M} (hx : x ∈ e.target) (v : TangentSpace I₂ (x,x)) :
    (mfderiv I₂ I₂ (D.exchange hn p e c) (x,x) v : E × E) =
      (D.project c x v.1 + D.project (-c) x v.2,D.project (-c) x v.1 + D.project c x v.2) := by
  let m := fun r (z : M × M) => D.mix hn p e r z.1 z.2
  have hs (r) : ContMDiffAt I₂ I₁ ∞ (m r) (x,x) :=
    D.mix_smooth hn r p (f := Prod.fst) (k := Prod.snd) (z := (x,x)) contMDiffAt_fst contMDiffAt_snd hx hx
  have hd (r) : (mfderiv I₂ I₁ (m r) (x,x) v : E) =
      D.project r x v.1 + D.project (-r) x v.2 := by
    have hh := D.mix_diagonal h he r (I := I₂) (f := Prod.fst) (k := Prod.snd) (z := (x,x))
      contMDiffAt_fst contMDiffAt_snd hx rfl v
    rw [mfderiv_fst,mfderiv_snd] at hh
    exact hh
  change (mfderiv I₂ I₂ (fun z => (m c z,m (-c) z)) (x,x) v : E × E) = _
  rw [mfderiv_prodMk ((hs c).mdifferentiableAt (by simp)) ((hs (-c)).mdifferentiableAt (by simp))]
  have hb := hd (-c)
  rw [neg_neg] at hb
  exact Prod.ext (hd c) hb

theorem mix_agree (h : D.Parallel) (he : Normal hn ρ p e)
    (he' : Normal hn ρ q e') (hc : c*c = 1)
    {U : Set M} (ho : IsOpen U) (hu : IsPreconnected U)
    (h₁ : U ⊆ e.target) (h₂ : U ⊆ e'.target) {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    D.mix hn p e c x y = D.mix hn q e' c x y := by
  let a := D.exchange hn p e c
  let b := D.exchange hn q e' c
  have ha : a (x,x) = (x,x) := Prod.ext (D.mix_self he c (h₁ hx)) (D.mix_self he (-c) (h₁ hx))
  have hb : b (x,x) = (x,x) := Prod.ext (D.mix_self he' c (h₂ hx)) (D.mix_self he' (-c) (h₂ hx))
  have hd : mfderiv I₂ I₂ a (x,x) = mfderiv I₂ I₂ b (x,x) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (D.exchange_deriv h he c (h₁ hx) v).trans (D.exchange_deriv h he' c (h₂ hx) v).symm
  have hh := Rectangles.rigid_open (g := g.prod g) (a := a) (b := b)
    (ho.prod ho) (hu.prod hu) (p := (x,x)) ⟨hx,hx⟩
    (fun z hz => D.exchange_iso h he hc z ⟨h₁ hz.1,h₁ hz.2⟩)
    (fun z hz => D.exchange_iso h he' hc z ⟨h₂ hz.1,h₂ hz.2⟩)
    (ha.trans hb.symm) hd
  exact congrArg Prod.fst (hh (x := (x,y)) ⟨hx,hy⟩)

theorem mix_center (h : D.Parallel) (he : Normal hn ρ p e)
    (he' : Normal hn ρ q e') (hc : c*c = 1) {y : M}
    (hq : dist q p < ρ/2) (hy : dist y q < ρ/2) :
    D.mix hn p e c q y = D.mix hn q e' c q y := by
  have hr : 0 < ρ/2 := dist_nonneg.trans_lt hq
  refine D.mix_agree h he he' hc Metric.isOpen_ball (isPreconnected_ball_of_complete g hn q (ρ/2))
    ?_ ?_ (Metric.mem_ball_self hr) hy
  · intro z hz
    rw [he.target,Metric.mem_ball]
    rw [Metric.mem_ball] at hz
    linarith only [dist_triangle z q p,hz,hq]
  intro z hz
  rw [he'.target,Metric.mem_ball]
  rw [Metric.mem_ball] at hz
  linarith only [hz,hr]

end TangentReflection
end AncientKRF.TwoPlanes
end
