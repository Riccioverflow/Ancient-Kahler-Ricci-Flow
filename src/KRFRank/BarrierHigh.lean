import KRFRank.BarrierData

/-! # Comparison at the nonsmooth distance function outside the central ball -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace ParabolicComparison
open Harnack hiding clock
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

open Propagation

variable {K D P ε : ℝ} {m : ℕ}


variable {d φ : ℝ → M → ℝ}

structure Upper (S : SolutionFamily (I := I) (M := M)) (m : ℕ) (D ε : ℝ)
    (d : ℝ → M → ℝ) (t : ℝ) (x : M) (f : ℝ → M → ℝ) (v : ℝ) : Prop where
  eq : f t x = (profile (ratio D d t x))^(2^m:ℕ)
  spatial : ∀ᶠ y in 𝓝 x, (profile (ratio D d t y))^(2^m:ℕ) ≤ f t y
  past : ∀ᶠ s in 𝓝[<] t, (profile (ratio D d s x))^(2^m:ℕ) ≤ f s x
  jet : ScalarJet S t x f v
  lower : ((2:ℝ)^m * rate (ratio D d t x) - 4^m * ε) * f t x ≤ clock t ^ 2 * v

omit [TopologicalSpace M] [T2Space M] in
theorem ratio_le (hd : 0 < D) (h : d t x ≤ φ t x) : ratio D d t x ≤ ratio D φ t x :=
  mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (mul_nonneg hd.le (Real.sqrt_nonneg _)))

theorem scaled_bounds {c w a q : ℝ} (h : Parameters K P m D ε)
    (hc : 0 < c) (hw : 1 ≤ (D*c)⁻¹*w)
    (ha : -(P/c) ≤ a) (hq : q ≤ 1^2) :
    (D*c)⁻¹*w / 4 ≤ c^2 * ((D*c)⁻¹/(2*c^2)*w + (D*c)⁻¹*a) ∧
    16 * (c^2 * ((D*c)⁻¹^2 * q)) ≤ ε := by
  have hd := h.positive
  constructor
  · have hh : -(P/D) ≤ c/D*a := by
      convert mul_le_mul_of_nonneg_left ha (show 0 ≤ c/D by positivity) using 1
      field_simp
    have he : P/D ≤ 1/4 := (div_le_iff₀ hd).mpr (by linarith [h.drift])
    rw [show c^2 * ((D*c)⁻¹/(2*c^2)*w + (D*c)⁻¹*a) = (D*c)⁻¹*w/2 + c/D*a by
      field_simp]
    linarith
  · field_simp
    linarith [h.slope]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem high_upper (h : Parameters K P m D ε) (ht : t < 0)
    (hu : 1 ≤ ratio D d t x) (raw : Raw S d 1 (P / clock t) t x φ) :
    ∃ f v, Upper S m D ε d t x f v := by
  have he : ratio D φ t x = ratio D d t x := by unfold ratio; rw [raw.eq]
  have hw := hu.trans_eq he.symm
  have j := raw.jet.weight _ (clock_inv_scale ht.le h.positive)
  obtain ⟨hj,hq⟩ := scaled_bounds h (clock_pos ht.le) hw raw.lower raw.slope
  rw [← slope_scale raw.jet.reg] at hq
  obtain ⟨h₁,h₂⟩ := high_estimate hw hj hq h.pos.le
  unfold ratio at h₁ h₂
  rw [← quartic_slope j] at h₂
  obtain ⟨v,jv,hv,_⟩ := repeated_square (quartic j) (by positivity) h₁ h₂ m
  refine ⟨_,v,?_,?_,?_,jv,?_⟩
  · change (1 + (ratio D φ t x - 1)^4)^(2^m:ℕ) = _
    rw [he,high hu]
  · filter_upwards [raw.spatial] with y hy
    exact pow_le_pow_left₀ (zero_le_one.trans (one_le _))
      (Height.dominates (ratio_le h.positive (d := d) (φ := φ) hy)) _
  · filter_upwards [raw.past] with s hs
    exact pow_le_pow_left₀ (zero_le_one.trans (one_le _))
      (Height.dominates (ratio_le h.positive (d := d) (φ := φ) hs)) _
  · rw [← he]
    exact hv

end ParabolicComparison
end AncientKRF
end
