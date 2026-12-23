import KRFRank.PlaneOrder

/-! # The sign of the ordered splitting is constant along transported frames -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
local notation "VF" => ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)

variable {a b : ℝ} {e : Fin 4 → TangentSpace I x}

theorem PlaneOrder.at_frame (D : PlaneOrder g J) (h : ProductSlice g J)
    (he : ProductAt g J x e) (u v : TangentSpace I x) :
    D.form x (e 0) (e 0) * D.form x u v = contrast g x e u v := by
  obtain ⟨f,hf,hd⟩ := D.frame x
  rw [hd,← h.split_kernel hf,h.split_kernel he,he.toAdapted.contrast_first,one_mul]

theorem PlaneOrder.unit (D : PlaneOrder g J) (h : ProductSlice g J)
    (he : ProductAt g J x e) :
    D.form x (e 0) (e 0) * D.form x (e 0) (e 0) = 1 :=
  (D.at_frame h he _ _).trans he.toAdapted.contrast_first

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem Stationary.continuousOn (hγ : ContMDiff Iᵣ I ∞ γ)
    {U : ∀ s, TangentSpace I (γ s)} (hu : ∀ t ∈ Icc a b, Stationary g γ U t) :
    ContinuousOn (fun t => (⟨γ t,U t⟩ : TangentBundle I M)) (Icc a b) := by
  intro t ht
  exact (mdifferentiableAt_tangentField_iff.mpr
    ⟨hγ.contMDiffAt.mdifferentiableAt (by simp),(hu _ ht).1⟩).continuousAt.continuousWithinAt

variable {A : Fin 4 → ∀ s, TangentSpace I (γ s)}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem contrast_continuousOn (hγ : ContMDiff Iᵣ I ∞ γ)
    (ha : ∀ i, ∀ t ∈ Icc a b, Stationary g γ (A i) t) (W : VF) :
    ContinuousOn (fun t => contrast g (γ t) (fun i => A i t) (W (γ t)) (W (γ t))) (Icc a b) := by
  have hc (i) : ContinuousOn (fun t => g.inner (γ t) (A i t) (W (γ t))) (Icc a b) :=
    continuousOn_g_inner_along_curve g (Stationary.continuousOn hγ (ha i))
      (W.contMDiff.continuous.comp hγ.continuous).continuousOn
  unfold contrast part
  exact (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).sub
    (((hc 2).mul (hc 2)).add ((hc 3).mul (hc 3)))

theorem PlaneOrder.transport_sign (D : PlaneOrder g J) (h : ProductSlice g J)
    (hγ : ContMDiff Iᵣ I ∞ γ)
    (ha : ∀ i, ∀ t ∈ Icc a b, Stationary g γ (A i) t)
    (he : ∀ t ∈ Icc a b, ProductAt g J (γ t) (fun i => A i t))
    (hs : D.form (γ a) (A 0 a) (A 0 a) = 1) :
    ∀ t ∈ Icc a b, D.form (γ t) = contrast g (γ t) (fun i => A i t) := by
  let s := fun t => D.form (γ t) (A 0 t) (A 0 t)
  have hu (t) (ht : t ∈ Icc a b) : s t * s t = 1 := D.unit h (he _ ht)
  have hc : ContinuousOn s (Icc a b) := by
    intro t ht
    obtain ⟨W,hw⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) (γ t) (A 0 t)
    let p := fun r => D.form (γ r) (W (γ r)) (W (γ r))
    have hp : Continuous p := (D.smooth W W).continuous.comp hγ.continuous
    have hn : p t ≠ 0 := by
      unfold p
      rw [hw]
      exact left_ne_zero_of_mul (show s t * s t ≠ 0 by rw [hu t ht]; norm_num)
    apply ((contrast_continuousOn hγ ha W t ht).div hp.continuousAt.continuousWithinAt hn).congr_of_eventuallyEq
    filter_upwards [self_mem_nhdsWithin,hp.continuousAt.continuousWithinAt.eventually
      (eventually_ne_nhds hn)] with r hr hr'
    exact (eq_div_iff hr').mpr (D.at_frame h (he r hr) _ _)
    exact (eq_div_iff hn).mpr (D.at_frame h (he t ht) _ _)
  intro t ht
  have hz : s t = 1 := by
    by_contra hne
    have hn : s t ≤ 0 := by
      have hm : s t = -1 := (mul_self_eq_mul_self_iff.mp
        ((hu t ht).trans (one_mul (1:ℝ)).symm)).resolve_left hne
      rw [hm]
      norm_num
    obtain ⟨r,hr,hr'⟩ := isPreconnected_Icc.intermediate_value ht
      (show a ∈ Icc a b from ⟨le_rfl,ht.1.trans ht.2⟩) hc
      (show 0 ∈ Icc (s t) (s a) from ⟨hn,le_trans zero_le_one hs.ge⟩)
    have h₀ := hu r hr
    rw [hr',zero_mul] at h₀
    exact zero_ne_one h₀
  funext u v
  have h₁ : s t * D.form (γ t) u v = _ := D.at_frame h (he _ ht) u v
  rwa [hz,one_mul] at h₁

end AncientKRF.TwoPlanes
end
