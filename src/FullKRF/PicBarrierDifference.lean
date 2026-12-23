import FullKRF.PicBarrierCoefficient

/-! # Comparing two optimal values in an orthonormal frame -/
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

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
variable [NeZero n]

theorem difference (ht : t < 0) (A B : Quad) {f : Fin rnk → Tx}
    (hf : ∀ i j, (gₜ).inner x (f i) (f j) = if i = j then 1 else 0)
    (ha : best (gₜ) A x ≤ C) (hb : best (gₜ) B x ≤ C) :
    |best (gₜ) A x - best (gₜ) B x| ≤ ∑ i, ∑ j,
      |(2*C+1)*readOne (A i) x (f j) - (2*C+1)*readOne (B i) x (f j)| := by
  have est (u v : Cx) (hu : mag (gₜ) u + mag (gₜ) v ≤ 2*C) :
      |score (gₜ) A u v - score (gₜ) B u v| ≤ ∑ i, ∑ j,
        |(2*C+1)*readOne (A i) x (f j) - (2*C+1)*readOne (B i) x (f j)| := by
    rw [score_eq,score_eq,sub_sub_sub_cancel_right,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp_rw [← mul_sub]
    exact one_bound hf (readOne (A i) x - readOne (B i) x)
      (parts u v i) ((part_le _ _ _ i).trans hu)
  obtain ⟨u,p,hu,_,he⟩ := attained F ht A x
  obtain ⟨v,q,hv,_,he'⟩ := attained F ht B x
  have hh := est u p ((maximum_size ht hu he).trans (by linarith only [ha]))
  have hl := est v q ((maximum_size ht hv he').trans (by linarith only [hb]))
  exact abs_le.mpr
    ⟨by linarith only [(abs_le.mp hl).1,le_best ht A hv,he'],
     by linarith only [(abs_le.mp hh).2,le_best ht B hu,he]⟩

open Asymptotics
theorem derivative_of_entries {ι ν : Type*} [Fintype ι] [Fintype ν] {f h : ℝ → ℝ} {s : ℝ} {A : Set ℝ}
    (B : ι → ν → ℝ → ℝ) (he : f s = h s) (hh : HasDerivAt h 0 s)
    (hB : ∀ i j, HasDerivAt (B i j) 0 s)
    (hle : ∀ t ∈ A, |h t - f t| ≤ ∑ i, ∑ j, |B i j t - B i j s|) :
    HasDerivWithinAt f 0 A s := by
  have hb (i j) : (fun t => |B i j t - B i j s|) =o[𝓝 s] fun t => t-s := by
    rw [isLittleO_iff]
    have h₁ := (hB i j).isLittleO
    simp only [smul_zero,sub_zero,isLittleO_iff,Real.norm_eq_abs] at h₁
    simpa only [Real.norm_eq_abs,abs_abs] using h₁
  have ht : (fun t => ∑ i, ∑ j, |B i j t - B i j s|) =o[𝓝 s] fun t => t-s :=
    IsLittleO.fun_sum fun i _ => IsLittleO.fun_sum fun j _ => hb i j
  have ho : (fun t => h t - f t) =O[𝓝[A] s] fun t => ∑ i, ∑ j, |B i j t - B i j s| := by
    refine IsBigO.of_bound' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (hle t ht').trans (le_abs_self _)
  have h₀ := hh.isLittleO
  simp only [smul_zero,sub_zero] at h₀
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [smul_zero,sub_zero,he]
  refine ((h₀.mono nhdsWithin_le_nhds).sub
    (ho.trans_isLittleO (ht.mono nhdsWithin_le_nhds))).congr_left ?_
  intro t
  change h t - h s - (h t - f t) = f t - h s
  ring


end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
