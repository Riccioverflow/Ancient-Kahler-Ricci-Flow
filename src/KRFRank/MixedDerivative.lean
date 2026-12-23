import KRFRank.DerivativeZero
import KRFRank.MixedRough

/-! # The spatial derivative of the curvature tensor annihilates every mixed bivector -/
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
open Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1700000

variable {x : M} {e : Fin 4 → TangentSpace I x}

open TensorNabla.Iterated TensorNabla.Regularity
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

local notation "VF" => ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)

def dRm (g : SmoothRiemannianMetric I M) (x : M) (u a b z w : TangentSpace I x) :=
  metricNabla0S g (metricRm04 g) x (Fin.cons u (vec4 a b z w))

theorem mixed_derivative (hk : IsKahler g J) (hb : ∀ y, BKAt g J y)
    (hs : ∀ y, ∃ f, ProductAt g J y f)
    (h : ProductAt g J x e) {a b : TangentSpace I x} (hm : Mixed g x e a b)
    (hr : roughLap0SField g (metricRm04 g) x (vec4 a b a b) = 0)
    (u z w : TangentSpace I x) : dRm g x u a b z w = 0 := by
  obtain ⟨A,ha,hA⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x a
  obtain ⟨B,hb',hB⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x b
  obtain ⟨Z,hz,hZ⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x z
  obtain ⟨W,hw,hW⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x w
  obtain ⟨X,hu,_⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x u
  let V := ![A,B,A,B]
  let L := ![A,B,Z,W]
  let N := ![Z,W,Z,W]
  have hV (i : Fin 4) : metricCov g (V i) x = 0 := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hA
    · exact hB
  have hL (i : Fin 4) : metricCov g (L i) x = 0 := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hZ
    · exact hW
  have he (y : M) : (fun i => V i y) = vec4 (A y) (B y) (A y) (B y) := by
    funext i; fin_cases i <;> rfl
  have hl (y : M) : (fun i => L i y) = vec4 (A y) (B y) (Z y) (W y) := by
    funext i; fin_cases i <;> rfl
  have hN (y : M) : (fun i => N i y) = vec4 (Z y) (W y) (Z y) (W y) := by
    funext i; fin_cases i <;> rfl
  have he' := he x
  have hl' := hl x
  rw [ha,hb'] at he'
  rw [ha,hb',hz,hw] at hl'
  let T := metricRm04 g
  let l := fun y => T y (fun i => L i y)
  let m := fun y => T y (fun i => N i y)
  have hls : ContMDiff I 𝓘(ℝ,ℝ) ∞ l := tensor0SField_eval_smooth_slots_contMDiffAt T L
  have hms : ContMDiff I 𝓘(ℝ,ℝ) ∞ m := tensor0SField_eval_smooth_slots_contMDiffAt T N
  have h₀ : T x (fun i => V i x) = 0 := by rw [he']; exact h.mixed hm a b
  have h₁ : l x = 0 := by unfold l; rw [hl']; exact h.mixed hm z w
  have h₂ (y : M) : T y (fun i => V i y) ≤ 0 := by
    obtain ⟨f,hf⟩ := hs y
    rw [he]
    simpa only [T,paperRm,metricRm04StandardAt_apply,neg_nonneg,metricRm04_apply] using
      hf.sectional_nonneg hk (hb y) (A y) (B y)
  have h₃ (i : Fin 4) (v : TangentSpace I x) :
      T x (Function.update (fun j => V j x) i v) = 0 := by
    rw [he']
    exact h.slots hm i v
  rw [← he'] at hr
  unfold dRm
  rw [← hl',← hu,← normal_derivative g T L X x hL]
  apply derivative_zero g T V x hV h₃ h₀ h₂ hr hls h₁ (C := 1 - m x) _ (X x)
  filter_upwards [hms.continuous.continuousAt.eventually
    (lt_mem_nhds (show m x - 1 < m x by linarith))] with y hy
  obtain ⟨f,hf⟩ := hs y
  have hC : (l y)^2 ≤ T y (fun i => V i y) * m y := by
    unfold l m
    rw [he,hl,hN]
    exact hf.cauchy hk (hb y) _ _ _ _
  have hm' : 0 ≤ m y + (1 - m x) := by change m x - 1 < m y at hy; linarith
  linarith only [hC,mul_nonpos_of_nonpos_of_nonneg (h₂ y) hm']

end AncientKRF.TwoPlanes
end
