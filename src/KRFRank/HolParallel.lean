import KRFRank.HolSpaceForm
import KRFRank.HolLaplacian
import KRFRank.FrameTransport

/-! # Constant holomorphic sectional curvature implies parallel curvature -/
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

variable {c : ℝ}

omit [CompleteSpace E] [BoundarylessManifold I M] [T2Space M] in
theorem Stationary.inner_near {U V : ∀ s, TangentSpace I (γ s)}
    (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : ∀ᶠ t in 𝓝 (0:ℝ), Stationary g γ U t)
    (hV : ∀ᶠ t in 𝓝 (0:ℝ), Stationary g γ V t) :
    ∀ᶠ t in 𝓝 (0:ℝ), g.inner (γ t) (U t) (V t) = g.inner (γ 0) (U 0) (V 0) := by
  obtain ⟨a,b,h₀,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.and hV)
  have he := Stationary.inner_const (a := a) (b := b) (g := g) (U := U) (V := V) hγ
    (fun _ ht => (hs ht).1) (fun _ ht => (hs ht).2)
  filter_upwards [hn] with t ht
  exact (he t ht).trans (he 0 h₀).symm

omit [BoundarylessManifold I M] in
theorem ConstantHol.along (h : ConstantHol g J c) (hk : IsKahler g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (z : Fin 4 → TangentSpace I (γ 0)) :
    metricNabla0S g (metricRm04 g) (γ 0) (Fin.cons (mfderiv Iᵣ I γ 0 (1:ℝ)) z) = 0 := by
  choose V he hp using fun i => line_transport hk hγ (z i)
  have hV (i : Fin 4) : ∀ᶠ t in 𝓝 (0:ℝ), Stationary g γ (V i) t :=
    (hp i).mono fun _ ht => ht.1
  have hJ (i : Fin 4) : ∀ᶠ t in 𝓝 (0:ℝ), Stationary g γ (fun s => J (γ s) (V i s)) t :=
    (hp i).mono fun _ ht => ht.2.1
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j,
      g.inner (γ t) (V i t) (V j t) = g.inner (γ 0) (V i 0) (V j 0) ∧
      g.inner (γ t) (V i t) (J (γ t) (V j t)) =
        g.inner (γ 0) (V i 0) (J (γ 0) (V j 0)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (Stationary.inner_near hγ (hV i) (hV j)).and
      (Stationary.inner_near hγ (hV i) (hJ j))
  let f := fun t => metricRm04 g (γ t) (fun i => V i t)
  have hv (t : ℝ) : f t =
      -complexSpaceTensor g J c (γ t) (V 0 t) (V 1 t) (V 2 t) (V 3 t) := by
    have h₁ : (fun i => V i t) = vec4 (I := I) (V 0 t) (V 1 t) (V 2 t) (V 3 t) :=
      by funext i; fin_cases i <;> rfl
    unfold f
    rw [h₁,← h.curvature hk,paperRm,neg_neg,metricRm04StandardAt_apply,metricRm04_apply]
  have hf : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hi] with t ht
    rw [hv,hv]
    have h₁ := fun i j => (ht i j).1
    have h₂ := fun i j => (ht i j).2
    simp only [complexSpaceTensor,h₁,h₂]
  have hd := stationary_derivative (metricRm04 g) hγ V (fun i => (hV i).self_of_nhds)
  have h₀ : (fun i => V i 0) = z := funext he
  rw [h₀] at hd
  exact hd.unique ((hasDerivAt_const (0:ℝ) (f 0)).congr_of_eventuallyEq hf)

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]


omit [BoundarylessManifold I M] in
theorem ConstantHol.parallel (h : ConstantHol g J c) (hk : IsKahler g J)
    (hc : RiemannianMetricComplete g) (x : M) :
    metricNabla0S g (metricRm04 g) x = 0 := by
  ext z
  let w := z 0
  let v := Fin.tail z
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  have hE : IsMetricNorm (I := I) g := fun z r =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g z r
  let γ := intrinsicGeodesic g hE x w
  have h₀ : γ 0 = x := intrinsicGeodesic_zero g hE x w
  have hv : (mfderiv Iᵣ I γ 0 (1:ℝ) : E) = w := intrinsicGeodesic_mfderiv_zero g hE x w
  have ha := h.along hk (intrinsicGeodesic_contMDiff g hE x w) v
  let Q (p : M) (u : E) := metricNabla0S g (metricRm04 g) p (Fin.cons u v)
  have hz : Fin.cons w v = z := Fin.cons_self_tail z
  change metricNabla0S g (metricRm04 g) x z = 0
  exact (congrArg (metricNabla0S g (metricRm04 g) x) hz.symm).trans
    ((congrArg₂ Q h₀ hv).symm.trans ha)

end AncientKRF.TwoPlanes
end
