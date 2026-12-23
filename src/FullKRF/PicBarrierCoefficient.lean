import FullKRF.PicBarrierDetect
import KRFRank.MixedEntries

/-! # Uniform bounds on components of optimal null vectors -/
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

omit [SigmaCompactSpace M] [T2Space M] in
theorem part_le (G : SmoothRiemannianMetric Iₙ M) (u v : Cx) (i : Fin 4) :
    G.inner x (parts u v i) (parts u v i) ≤ mag G u + mag G v := by
  unfold mag
  fin_cases i <;> simp [parts] <;>
    linarith only [norm_nonneg' G u.1,norm_nonneg' G u.2,norm_nonneg' G v.1,norm_nonneg' G v.2]

omit [SigmaCompactSpace M] [T2Space M] in
theorem one_bound {f : Fin rnk → Tx}
    (hf : ∀ i j, G.inner x (f i) (f j) = if i = j then 1 else 0)
    (A : Tx →ₗ[ℝ] ℝ) (w : Tx) (hw : G.inner x w w ≤ C) :
    |A w| ≤ ∑ j, |(C+1)*A (f j)| := by
  have hi : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (G.inner x (f i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,hf] using hh
  have hdim : Fintype.card (Fin rnk) = Module.finrank ℝ (Tx) := Fintype.card_fin _
  let b := basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have hb : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have ho : ∀ i j, G.inner x (b i) (b j) = if i = j then 1 else 0 := by rwa [hb]
  have hle (i) :
      |G.inner x (f i) w| ≤ C+1 := by
    have hsum := parseval_frame ho w
    rw [hb] at hsum
    have h := Finset.single_le_sum (f := fun i => G.inner x (f i) w ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hsum] at h
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (G.inner x (f i) w + 1)],
      by nlinarith [sq_nonneg (G.inner x (f i) w - 1)]⟩
  have he := orth_coordinates b ho w
  rw [hb] at he
  rw [← he,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hle _).trans (le_abs_self _)) (abs_nonneg _)

variable [NeZero n]
theorem maximum_size (ht : t < 0) (hz : sec (gₜ) u v = 0)
    (he : score (gₜ) B u v = best (gₜ) B x) :
    mag (gₜ) u + mag (gₜ) v ≤ 2 * best (gₜ) B x := by
  have hs := sec_scale (gₜ) u v (1/2) (1/2)
  rw [hz,mul_zero] at hs
  have hl := le_best ht B hs
  simp only [score,linear,mag,Prod.smul_fst,Prod.smul_snd,map_smul,smul_apply,smul_eq_mul] at he hl ⊢
  linarith only [he,hl]

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
