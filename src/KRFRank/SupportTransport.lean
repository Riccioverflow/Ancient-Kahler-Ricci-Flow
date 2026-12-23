import KRFRank.DerivativeComparison
import KRFRank.SupportEntries
import KRFRank.NormalLineForm
import KRFRank.FrameTransport
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame

/-! # Transport of fiberwise maxima in a parallel frame -/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


open DifferentialGeometry.Geometry.Connection.ParallelTransport
variable {γ : ℝ → M} {U V : ∀ t, TangentSpace I (γ t)} {s b : ℝ}

omit [BoundarylessManifold I M] [CompleteSpace E]

theorem normal_entry_derivative (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : Stationary g γ U s) (hV : Stationary g γ V s)
    (hB : ∀ u v w, metricNabla0S g B (γ s) (vec3 w u v) = 0) :
    HasDerivAt (fun t => formAt B (γ t) (U t) (V t)) 0 s := by
  let W : Fin 2 → ∀ t, TangentSpace I (γ t) := ![U,V]
  have hw (i : Fin 2) : Stationary g γ (W i) s := by
    fin_cases i
    · exact hU
    exact hV
  have he (r : ℝ) : (fun i => W i r) = vec2 (I := I) (U r) (V r) := by
    funext i; fin_cases i <;> rfl
  have hf (w : TangentSpace I (γ s)) : Fin.cons w (vec2 (I := I) (U s) (V s)) =
      vec3 (I := I) w (U s) (V s) := by funext i; fin_cases i <;> rfl
  have hd := stationary_derivative B hγ W hw
  simp only [he,hf,hB] at hd
  exact hd

variable [CompactSpace M] [ConnectedSpace M]

theorem HorizontalSet.support_along (h : HorizontalSet g S)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (A : ℝ → B₂)
    (ha : ∀ s v w, formAt (A s) (γ s) v w = g.inner (γ s) (U s) v * g.inner (γ s) (U s) w)
    (hd : ∀ s v w a, metricNabla0S g (A s) (γ s) (vec3 a v w) = 0)
    (t : ℝ) (ht : t ∈ Icc 0 b) :
    fiberSupport S (A t) (γ t) = fiberSupport S (A 0) (γ 0) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g (γ 0)
  obtain ⟨Z,_,dZ,pZ,hZ⟩ := exists_parallel_orthonormal_frame_of_contMDiff g γ
    (N := 2) le_rfl (hγ.of_le (by decide)) hb e he
  have hZ' (i) : ∀ r ∈ Icc 0 b, Stationary g γ (Z i) r := fun r hr =>
    ⟨dZ i r hr,pZ i r hr⟩
  let f := fun r => fiberSupport S (A r) (γ r)
  have hf (s) (hs : s ∈ Icc 0 b) : HasDerivWithinAt f 0 (Icc 0 b) s := by
    let L := fun i j r => formAt (A s) (γ r) (Z i r) (Z j r)
    have hL (i j) : HasDerivAt (L i j) 0 s :=
      normal_entry_derivative hγ (hZ' i s hs) (hZ' j s hs) (hd s)
    have h₀ := h.support_curve (hγ.mdifferentiable (by simp) s)
      (B := A s) (fun u v => hd s u u v)
    refine derivative_comparison (h := fun r => fiberSupport S (A s) (γ r)) L rfl h₀ hL ?_
    intro r hr
    have heq (i j) : L i j s = formAt (A r) (γ r) (Z i r) (Z j r) := by
      unfold L
      rw [ha,ha,Stationary.inner_const hγ hU (hZ' i) s hs,
        Stationary.inner_const hγ hU (hZ' j) s hs,Stationary.inner_const hγ hU (hZ' i) r hr,
        Stationary.inner_const hγ hU (hZ' j) r hr]
    simp only [heq]
    exact h.support_difference (A s) (A r) (f := fun i => Z i r) (hZ r hr)
  refine (convex_Icc (0:ℝ) b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := f) (fun s hs => (hf s hs).differentiableWithinAt) ?_ ht ⟨le_rfl,hb.le⟩
  intro s hs
  rw [(hf s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hb s hs)]
  simp

end AncientKRF.TwoPlanes
end
