import FullKRF.ObcBarrier

/-! # Quartic cutoff constant near the center -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set Harnack Harnack.Jets Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Family
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {x : M} {f k : ℝ → M → ℝ}
  {a b c t A D L : ℝ}

def cutoff (r : ℝ) := max (2 - profile r) 0

theorem cutoff_cont : Continuous cutoff :=
  (continuous_const.sub profile_cont).max continuous_const

theorem cutoff_nn (r : ℝ) : 0 ≤ cutoff r := le_max_right _ _

theorem cutoff_le (r : ℝ) : cutoff r ≤ 1 :=
  max_le (by linarith [one_le r]) zero_le_one

theorem cutoff_flat (h : a ≤ 1) : cutoff a = 1 := by
  rw [cutoff,flat h]
  norm_num

theorem cutoff_inside (h : 0 < cutoff a) : a < 2 := by
  have h₁ : profile a < 2 :=
    sub_pos.mp ((lt_max_iff.mp h).resolve_right (lt_irrefl _))
  by_contra! he
  rw [high (by linarith : 1 ≤ a)] at h₁
  linarith [one_le_pow₀ (show 1 ≤ a-1 by linarith) (n := 4)]

theorem subtract_quartic (hf : ScalarJet S t x f c) :
    let φ := fun s y => 1 - (f s y - 1)^4
    ScalarJet S t x φ (12*(f t x - 1)^2*slopeSq (S.metric t) (f t) x - 4*(f t x - 1)^3*c) ∧
    slopeSq (S.metric t) (φ t) x =
      16 * (f t x - 1)^6 * slopeSq (S.metric t) (f t) x := by
  obtain ⟨h₁,h₂⟩ := offset hf
  have h₃ := square (square h₁)
  have h₄ := h₃.weight (fun _ => -1) (hasDerivAt_const t _)
  have h₅ := (constant S x t 1).add h₄
  rw [square_slope h₁.reg,h₂] at h₅
  have e : (fun s y => 1 - (f s y - 1)^4) =
      (fun s y => 1 + (-1)*((f s y - 1)^2)^2) := by funext s y; ring
  dsimp only
  rw [e]
  constructor
  · convert h₅ using 1
    ring
  · have h : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun _ : M => (1:ℝ)) x := mdifferentiableAt_const
    have hs := slope_scale h₃.reg (-1)
    rw [square_slope (square h₁).reg,square_slope h₁.reg,h₂] at hs
    have e' : (fun y => 1 - (f t y - 1)^4) =
        (fun y => 1 + (-1)*((f t y - 1)^2)^2) := congrFun e t
    rw [e']
    simp only [slopeSq,gradientFun_add _ h h₄.reg.first.self_of_nhds,gradientFun_const,zero_add]
    unfold slopeSq at hs
    rw [hs]
    ring

structure CutLower (S : SolutionFamily (I := I) (M := M)) (R : ℝ → M → ℝ)
    (D A t : ℝ) (x : M) (φ : ℝ → M → ℝ) : Prop where
  eq : φ t x = cutoff (R t x)
  spatial : ∀ᶠ y in 𝓝 x, φ t y ≤ cutoff (R t y)
  past : ∀ᶠ s in 𝓝[<] t, φ s x ≤ cutoff (R s x)
  jet : ScalarJet S t x φ (heat S t x φ)
  slope : slopeSq (S.metric t) (φ t) x ≤ 16*D^2
  upper : heat S t x φ ≤ 4*A + 12*D^2


end AncientKRF.Paper.Orthogonal
end
