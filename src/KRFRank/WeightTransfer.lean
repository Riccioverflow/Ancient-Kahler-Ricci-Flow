import KRFRank.NoDeficit

/-! # Recovering an ambient Hessian eigenvector from the time-one rotation -/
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
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {L : List ℝ} {h : StrictShrinker G J f}

open Finset
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "Rk" => Module.finrank ℝ Eu
local notation "Tw" => TangentSpace I₁
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace



omit [SigmaCompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem FastSlice.of_turn (H : FastSlice h p q r)
    {x : M} (hx : gradFun G f x = 0) {w : Tw x} {a : ℝ} (ha : |a| < 1)
    (hw : (mfderiv I₁ I₁ (action h.kahler f 1) x w : Eu) =
      Real.cos a • (w : Eu) + Real.sin a • (J x w : Eu)) : Weight G x w a := by
  obtain ⟨e,d,he,hd⟩ := weight_basis h.kahler h.positive x
  unfold Weight
  conv_lhs => rw [← orth_coordinates e he w]
  conv_rhs => rw [← orth_coordinates e he w]
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : G.inner x (e i) w = 0
  · rw [hi,zero_smul,map_zero,smul_zero]
  have hc := (hd i).spin_angle (hk := h.kahler) (t := 1) (w := w) h.soliton hx hw
    ((G.symm x w (e i)).trans_ne hi)
  have hf : |d i| < 1 := (H.bound x _ _ (e.ne_zero i) (hd i)).trans_lt
    (H.small.trans (by norm_num))
  have he' : d i = a := by
    rw [mul_one] at hc
    have hlt : |d i-a| < 2*Real.pi :=
      (abs_sub _ _).trans_lt (by linarith only [hf,ha,Real.pi_gt_three])
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hlt
    exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp hc)
  rw [map_smul,hd i,he',smul_comm]

omit [SigmaCompactSpace M] in
theorem FastSlice.transport_weights (H : FastSlice h p q r)
    {x y : M} (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (hc : y ∈ fixedComponent (action h.kahler f 1) x)
    {e : Module.Basis (Fin Rk) ℝ (Tw x)} {a : Fin Rk → ℝ}
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (ha : ∀ i, Weight G x (e i) (a i)) :
    ∃ v : Fin Rk → Tw y, (∀ i j, G.inner y (v i) (v j) = if i = j then 1 else 0) ∧
      ∀ i, Weight G y (v i) (a i) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hg : RiemannianMetricComplete G := by constructor; infer_instance
  have hu : RotatingFrame G J (action h.kahler f 1) x a := by
    refine ⟨e,he,fun i => ?_⟩
    simpa only [mul_one] using (ha i).linearization h.kahler h.soliton hx 1
  obtain ⟨v,hv,hw⟩ := hu.component hg h.kahler (action_isometry h.kahler h.soliton 1)
    (action_fixed h.kahler hx _) hc
  exact ⟨v,hv,fun i => H.of_turn hy ((H.bound x _ _ (e.ne_zero i) (ha i)).trans_lt
    (H.small.trans (by norm_num))) (hw i)⟩

end Soliton

end AncientKRF
end
