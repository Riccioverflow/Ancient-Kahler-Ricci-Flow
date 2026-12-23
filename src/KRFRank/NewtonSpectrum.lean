import KRFRank.NewtonField

/-! # The last Newton transform of a Kähler Hessian vanishes -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Newton
open TwoPlanes
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯

variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) x)}
  {d : Fin (Module.finrank ℝ E) → ℝ}


omit [CompleteSpace E] in
theorem trace_law (hd : ∀ i, Weight g x (e i) (d i)) : TraceLaw d (coeff g x) := by
  constructor
  · rfl
  intro k
  let A := compose (transform g k) (shift g)
  have ha (i) : A x (e i) = (d i * remove (coeff g x) (d i) k) • e i := by
    change transform g k x (shift g x (e i)) = _
    rw [shift_weight (hd i),map_smul,transform_weight (hd i),smul_smul]
  have ht : trace A x = ∑ i, d i * remove (coeff g x) (d i) k := by
    change LinearMap.trace ℝ (V x) (A x).toLinearMap = _
    rw [LinearMap.trace_eq_matrix_trace ℝ e,Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    change e.repr (A x (e i)) i = _
    rw [ha i]
    simp
  rw [← ht]
  change trace A x = 2*((k:ℝ)+1) * (trace A x / (2*((k:ℝ)+1)))
  rw [mul_div_cancel₀ _ (by positivity : 2*((k:ℝ)+1) ≠ 0)]

theorem transform_top (hk : IsKahler g J) (hb : StrictBK g J)
    {m : ℕ} (hm : Rk = 2*m) (x : M) (v : V x) : transform g m x v = 0 := by
  obtain ⟨e,d,he,hd⟩ := weight_basis hk hb x
  have ht := (trace_law hd).top (paired_spectrum hk he hd) ((Fintype.card_fin _).trans hm)
  rw [← e.sum_repr v,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,transform_weight (hd i),ht,zero_smul,smul_zero]

end AncientKRF.Soliton.Newton
end
