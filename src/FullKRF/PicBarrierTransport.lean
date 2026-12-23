import FullKRF.PicBarrierSlope
import FullKRF.PicBarrierDifference
import FullKRF.PicBarrierFrame
import KRFRank.LocalTransport

/-! # Parallel invariance of complex null two-planes for ancient weak PIC₂ flows -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

open DifferentialGeometry.Geometry.Connection.ParallelTransport
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [NeZero n] {γ : ℝ → M} {P Q U V : ∀ r, TangentSpace (𝓡 n) (γ r)}

theorem null_transport (h : WeakPIC2 F) (ht : t < 0)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hb : 0 < b)
    (hP : ∀ r ∈ Icc 0 b, Stationary (gₜ) γ P r)
    (hQ : ∀ r ∈ Icc 0 b, Stationary (gₜ) γ Q r)
    (hU : ∀ r ∈ Icc 0 b, Stationary (gₜ) γ U r)
    (hV : ∀ r ∈ Icc 0 b, Stationary (gₜ) γ V r)
    (a : ℝ) (ha : a ∈ Icc 0 b) :
    sec (gₜ) (x := γ a) (P a,Q a) (U a,V a) = 0 ↔
      sec (gₜ) (x := γ 0) (P 0,Q 0) (U 0,V 0) = 0 := by
  choose A hr hn hs using fun r => represent (gₜ) (x := γ r) (P r,Q r) (U r,V r)
  rw [(hr a).detect ht,(hr 0).detect ht,parallel_weight hγ hP hQ ha,parallel_weight hγ hU hV ha]
  suffices best (gₜ) (A a) (γ a) = best (gₜ) (A 0) (γ 0) by rw [this]
  obtain ⟨e,he⟩ := exists_orthonormal_basis (gₜ) (γ 0)
  obtain ⟨Z,_,dZ,pZ,hZ⟩ := exists_parallel_orthonormal_frame_of_contMDiff (gₜ) γ
    (N := 2) le_rfl (hγ.of_le (by decide)) hb e he
  have hZ' (i) : ∀ r ∈ Icc 0 b, Stationary (gₜ) γ (Z i) r := fun r hr =>
    ⟨dZ i r hr,pZ i r hr⟩
  let f := fun r => best (gₜ) (A r) (γ r)
  have hf (s) (hs' : s ∈ Icc 0 b) : HasDerivWithinAt f 0 (Icc 0 b) s := by
    obtain ⟨R,_,hR⟩ := upper F ht (hs s)
    let C := max R (mag (gₜ) (x := γ 0) (P 0,Q 0) + mag (gₜ) (x := γ 0) (U 0,V 0))
    let L := fun i j r => (2*C+1) * readOne (A s i) (γ r) (Z j r)
    have hL (i j) : HasDerivAt (L i j) 0 s := by
      simpa only [mul_zero] using
        (normal_entry hγ (hZ' j s hs') (hn s) i).const_mul (2*C+1)
    have h₀ := supported_curve h ht (hs s) (hγ.mdifferentiable (by simp) s) (hn s)
    refine derivative_of_entries (h := fun r => best (gₜ) (A s) (γ r)) L rfl h₀ hL ?_
    intro r hrr
    have heq (i j) : L i j s = (2*C+1)*readOne (A r i) (γ r) (Z j r) := by
      have he := fun {s} => parallel_entry (s := s) hγ hP hQ hU hV A hr (hZ' j) i
      unfold L
      rw [he hs',he hrr]
    simp only [heq]
    apply difference ht (A s) (A r) (f := fun j => Z j r) (hZ r hrr)
    · obtain ⟨p,q,hq,_,he⟩ := attained F ht (A s) (γ r)
      exact he.ge.trans ((hR _ _ _ hq).trans (le_max_left _ _))
    refine ((hr r).bound ht).trans ?_
    rw [parallel_weight hγ hP hQ hrr,parallel_weight hγ hU hV hrr]
    exact le_max_right _ _
  refine (convex_Icc (0:ℝ) b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := f) (fun s hs => (hf s hs).differentiableWithinAt) ?_ ha ⟨le_rfl,hb.le⟩
  intro s hs'
  rw [(hf s hs').hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hb s hs')]
  simp

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
