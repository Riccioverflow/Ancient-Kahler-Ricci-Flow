import FullKRF.BlockEarlier
import FullKRF.BlockSwap
import KRFRank.PastTransfer

/-! # A uniform transfer of the noncollapse constant in a compact splitting -/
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

open Factor
namespace CompactBlock

def radiusRatio (D : ℕ) : ℝ := min 1 (Real.sqrt ((D:ℝ)+1))⁻¹

theorem ratio_pos (D : ℕ) : 0 < radiusRatio D := by unfold radiusRatio; positivity

def childConstant (D d : ℕ) (c : ℝ) :=
  c / unitVol (D-d) * radiusRatio D ^ d / volumeLoss d

theorem child_pos (D d : ℕ) (h : 0 < κ) : 0 < childConstant D d κ :=
  div_pos (mul_pos (div_pos h (unitVol_pos _)) (pow_pos (ratio_pos _) _)) (volumeLoss_pos _)

theorem ratio_bound {D : ℕ} {r : ℝ} (hr : 0 < r) :
    (D:ℝ) / r^2 ≤ 1/(radiusRatio D*r)^2 := by
  have hd := ratio_pos D
  have hi : radiusRatio D ^ 2 ≤ ((D:ℝ)+1)⁻¹ := by
    have hu := pow_le_pow_left₀ hd.le (min_le_right 1 (Real.sqrt ((D:ℝ)+1))⁻¹) 2
    rwa [inv_pow,Real.sq_sqrt (by positivity)] at hu
  rw [mul_pow,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (sq_pos_of_pos hr).le
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul (by linarith : (D:ℝ) ≤ D+1) hi (sq_nonneg _) (by positivity)).trans_eq
    (mul_inv_cancel₀ (by positivity))

namespace Split
variable {C A B : CompactBlock.{u}}

theorem nc (s : Split C A B) (h : C.F.Noncollapsed κ) :
    A.F.Noncollapsed (childConstant C.d A.d κ) := by
  let : IsManifold (𝓡 A.d) 1 A.X := IsManifold.of_le (I := 𝓡 A.d) (n := ∞) (by decide)
  let : IsManifold (𝓡 B.d) 1 B.X := IsManifold.of_le (I := 𝓡 B.d) (n := ∞) (by decide)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin A.d))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin B.d))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hκ := (h 0 le_rfl).1
  have hd := ratio_pos C.d
  have hs : C.d - A.d = B.d := by rw [← s.dim]; omega
  unfold childConstant
  rw [hs]
  refine nc_of_earlier_balls A.sol.kahler A.sol.bk A.sol.bounded hd (min_le_left _ _)
    (div_pos hκ (unitVol_pos _)) ?_
  intro t ht r hr p
  have ht' : t-r^2 ≤ 0 := (sub_le_self _ (sq_nonneg _)).trans ht
  have hn := (h _ ht').cross s.e
  rw [s.metric _ ht'] at hn
  have he : (A.d:ℝ) / r^2 + B.d / r^2 ≤ 1/(radiusRatio C.d*r)^2 := by
    rw [← add_div,← Nat.cast_add,s.dim]
    exact ratio_bound hr
  have hh := factor_bounds _ _ (A.F.complete _ ht') (B.F.complete _ ht')
    (ricci_lower (A.sol.kahler _ ht') (A.sol.bk _ ht'))
    (ricci_lower (B.sol.kahler _ ht') (B.sol.bk _ ht')) hn
    p (Classical.arbitrary B.X) (mul_pos hd hr)
      (fun x _ y _ => (add_le_add (A.earlier ht hr x) (B.earlier ht hr y)).trans he)
  simpa only [finrank_euclideanSpace_fin] using hh.1

end Split
end CompactBlock

end Paper
end AncientKRF
end
