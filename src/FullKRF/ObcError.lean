import FullKRF.ObcSize
import FullKRF.ObcTrace

/-! # Quantifying the error as the space form perturbation tends to zero -/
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
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


private theorem product_error {a b c d L : ℝ} (ha : |a| ≤ 2*L) (hb : |b| ≤ 2*L)
    (hc : |c-a| ≤ 6*δ) (hd : |d-b| ≤ 6*δ) :
    |c*d-a*b| ≤ 6*δ*(4*L+6*δ) := by
  have hp := (abs_nonneg _).trans hc
  have hh : |d| ≤ 2*L+6*δ := by
    calc
      _ = |b + (d-b)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hb hd)
  rw [show c*d-a*b = (c-a)*d + (d-b)*a by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hc hh (abs_nonneg _) hp)
    (mul_le_mul hd ha (abs_nonneg _) hp)).trans_eq (by ring)

variable [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]
local notation "Rk" => Module.finrank ℝ E
local notation "R" => paperRm g x
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}

/-- The loss is linear in δ on any bounded-curvature region and does
not involve the coefficient of the Hermitian penalty. -/
theorem anti_lower (hk : IsKahler g J)
    (he : ∀ i k, g.inner x (e i) (e k) = if i = k then 1 else 0)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (hδ : 0 ≤ δ) (h : ∀ a b : Vx, 0 ≤ test g J α δ a b)
    (hz : test g J α δ u v = 0) :
    -((Rk:ℝ)^2 * (12*δ*(4*rmNorm g x+6*δ))) ≤ antiTrace R (j) e u v := by
  have hp := (contact_of_test hk h hz).anti_nonnegative he
  let c := 12*δ*(4*rmNorm g x + 6*δ)
  have hq : antiTrace (shifted g J δ x) (j) e u v ≤
      antiTrace R (j) e u v + ∑ _i : Fin Rk, ∑ _k : Fin Rk, c := by
    unfold antiTrace
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    have h₁ : g.inner x (e i) (e i) = 1 := by simp [he]
    have h₂ : g.inner x (e l) (e l) = 1 := by simp [he]
    obtain ⟨ha,_,ha',_⟩ := part_bound hk hδ hu hu h₁ h₂
    obtain ⟨hb,_,hb',_⟩ := part_bound hk hδ hv hv h₁ h₂
    obtain ⟨_,hd,_,hd'⟩ := part_bound hk hδ hu hv h₁ h₂
    unfold c
    linarith only [(abs_le.mp (product_error ha hb ha' hb')).2,
      (abs_le.mp (product_error hd hd hd' hd')).1]
  have hh := hp.trans hq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c] at hh
  linarith only [hh]

end AncientKRF.Paper.Orthogonal
end
