import KRFRank.FixedParallel

/-! # Constancy of the rotation of a Kähler line along a fixed curve -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

def Rotates (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (A : M ≃ₘ⟮I,I⟯ M) (x : M) (a b : ℝ) : Prop :=
  ∃ v : TangentSpace I x, g.inner x v v = 1 ∧
    (mfderiv I I A x v : E) = a • (v:E) + b • (J x v : E)

theorem Rotates.along {a b : ℝ} (hk : IsKahler g J)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I I A x v) (mfderiv I I A x w) = g.inner x v w)
    (hc : ContMDiff Iᵣ I ∞ γ) (hh : ∀ s, A (γ s) = γ s)
    (h₀ : Rotates g J A (γ 0) a b) : Rotates g J A (γ 1) a b := by
  obtain ⟨u,hu,he⟩ := h₀
  obtain ⟨δ,hδ,V,hv,hd,hp,hs⟩ :=
    Construction.parallelTransport_section_contMDiffOn_Ioo g γ hc zero_lt_one u
  have hsub : Icc (0:ℝ) 1 ⊆ Ioo (-δ) (1+δ) := by
    intro t ht
    exact ⟨by linarith only [hδ,ht.1],by linarith only [hδ,ht.2]⟩
  have hV (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : Stationary g γ V s := ⟨hd s (hsub h),hp s (hsub h)⟩
  let W (s : ℝ) : TangentSpace I (γ s) := J (γ s) (V s)
  have hW (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : Stationary g γ W s := by
    obtain ⟨hJ,hJ'⟩ := Cover.rotate_along hk V s (hs.contMDiffAt (isOpen_Ioo.mem_nhds (hsub h)))
    constructor
    · exact ((contMDiffAt_tangentField_iff (V := W)).mp hJ).2.differentiableAt (by simp)
    exact hJ'.trans (by rw [(hV s h).2,map_zero])
  let X (s : ℝ) : TangentSpace I (γ s) := (mfderiv I I A (γ s) (V s) : E)
  let Y (s : ℝ) : TangentSpace I (γ s) := a • V s + b • W s
  have hX (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : Stationary g γ X s :=
    fixed_parallel (hV s h) ha hh (hc.mdifferentiable (by simp) s)
  have hY (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : Stationary g γ Y s :=
    parallel_add (parallel_mul a (hV s h)) (parallel_mul b (hW s h))
  have hxy : X 0 = Y 0 := by
    dsimp only [X,Y,W]
    rw [hv]
    exact he
  have hi := Construction.parallel_transport_preserves_inner_product g γ (N := 2) le_rfl
    (hc.of_le (by decide)) (lo := 0) (hi := 1) V V (fun s h => (hV s h).1)
    (fun s h => (hV s h).1) (fun s h => (hV s h).2) (fun s h => (hV s h).2)
  have hz := Construction.parallel_transport_unique_of_eq_at_point g γ (N := 2) le_rfl
    (hc.of_le (by decide)) (lo := 0) (hi := 1) X Y (fun s h => (hX s h).1)
    (fun s h => (hY s h).1) (fun s h => (hX s h).2) (fun s h => (hY s h).2)
    (left_mem_Icc.mpr zero_le_one) hxy
  refine ⟨V 1,?_,hz 1 (right_mem_Icc.mpr zero_le_one)⟩
  rw [hi 1 (right_mem_Icc.mpr zero_le_one),hv,hu]

end AncientKRF.Soliton
end
