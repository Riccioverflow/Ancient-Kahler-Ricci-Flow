import KRFRank.HamTransform
import KRFRank.TransverseUniform

/-! # A smooth polynomial approximation to the inverse Hessian on its nonzero eigenspaces -/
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

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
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

open HomBundle HomBundle.General
local notation "lc" => leviCivitaConnection g
local notation "Dg" => homBundleCovariantDerivativeGen I₁ M E V E V lc lc
variable {u v w : TangentSpace 𝓘(ℝ,E) x}


open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open EntropyRigidity


open MeasureTheory DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₁ M
variable {s ε a : ℝ} {B : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {P : ℝ → ℝ}

theorem apply_critical
    (hz : gradFun g f x = 0) (A : EndF) (v : V x) :
    lc (fieldOnGrad g f A) x v = A x (hess g f x v) := by
  have hi : Dg A x v (gradG g f x) =
      lc (fieldOnGrad g f A) x v - A x (lc (gradG g f) x v) :=
    homBundleCovariantDerivativeGen_apply I₁ M E V E V lc lc A (gradG g f) x v
  have hz' : gradG g f x = 0 := hz
  rw [hz',map_zero] at hi
  exact sub_eq_zero.mp hi.symm

def pseudo (g : SmoothRiemannianMetric I₁ M) (f : SF) : ℕ → EndF
  | 0 => 0
  | k+1 => hess g f + compose (identity - compose (hess g f) (hess g f)) (pseudo g f k)

omit [T2Space M] in
theorem pseudo_action {a : ℝ} (hw : Eigen g f x v a) (k : ℕ) :
    pseudo g f k x (hess g f x v) = (1 - (1-a^2)^k) • v := by
  induction k with
  | zero =>
    change (0 : V x) = _
    rw [pow_zero,sub_self,zero_smul]
  | succ k ih =>
    change hess g f x (hess g f x v) + (pseudo g f k x (hess g f x v) -
      hess g f x (hess g f x (pseudo g f k x (hess g f x v)))) = _
    rw [ih]
    unfold Eigen at hw
    simp only [hw,map_smul,smul_smul,← sub_smul,← add_smul]
    congr 1
    ring

omit [T2Space M] in
theorem pseudo_commute (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (x : M) (v : V x) :
    hess g f x (pseudo g f k x v) = pseudo g f k x (hess g f x v) := by
  induction k with
  | zero => exact map_zero (hess g f x)
  | succ k ih =>
    change hess g f x (hess g f x v + (pseudo g f k x v -
      hess g f x (hess g f x (pseudo g f k x v)))) =
      hess g f x (hess g f x v) + (pseudo g f k x (hess g f x v) -
        hess g f x (hess g f x (pseudo g f k x (hess g f x v))))
    rw [map_add,map_sub,ih]

def projected (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) : VF :=
  fieldOnGrad g f (pseudo g f (2*k))

theorem div_projected
    (hz : gradFun g f x = 0) (hd : ∀ i, Eigen g f x (e i) (d i)) (k : ℕ) :
    divergenceG g (projected g f k) x = ∑ i, (1 - (1-(d i)^2)^(2*k)) := by
  rw [← divergence_levi_eq,divergence_eq]
  change LinearMap.trace ℝ (V x) (lc (projected g f k) x).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ e,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change e.repr (lc (fieldOnGrad g f (pseudo g f (2*k))) x (e i)) i = _
  rw [apply_critical hz,pseudo_action (hd i)]
  simp

theorem pseudo_bound (x : M) (v : V x) (k : ℕ) :
    g.inner x v (hess g f x (pseudo g f (2*k) x v)) ≤ g.inner x v v := by
  obtain ⟨e,d,he,hd⟩ := eigenbasis g f x
  rw [pseudo_commute]
  conv_lhs => arg 2; rw [← orth_coordinates e he v]
  conv_rhs => arg 2; rw [← orth_coordinates e he v]
  simp only [map_sum,map_smul,pseudo_action (hd _),smul_eq_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [g.symm x v (e i)]
  have hp : 0 ≤ (1-(d i)^2)^(2*k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  linarith only [mul_nonneg hp (sq_nonneg (g.inner x (e i) v))]

theorem projected_estimate
    (x : M) (k : ℕ) :
    mvfderiv I₁ (gradSq g f) x (projected g f k x) ≤ 2 * gradSq g f x := by
  rw [gradSq_deriv]
  exact mul_le_mul_of_nonneg_left (pseudo_bound (g := g) (f := f) x (gradG g f x) k) two_pos.le

theorem projected_limit
    (hz : gradFun g f x = 0)
    (h : ∀ (v : V x) (a : ℝ), v ≠ 0 → Eigen g f x v a → |a| < 1) :
    Tendsto (fun k : ℕ => divergenceG g (projected g f k) x) atTop
      (𝓝 ((Rk : ℝ) - Module.finrank ℝ (space g f x 0))) := by
  obtain ⟨e,d,he,hd⟩ := eigenbasis g f x
  have ht := weight_convergence (d := d) (fun i => h _ _ (e.ne_zero i) (hd i))
  rw [Fintype.card_fin,eigen_count he hd] at ht
  exact ht.congr' (Eventually.of_forall fun k => (div_projected hz hd k).symm)

variable {r : ℝ}

theorem projected_mono
    (hz : gradFun g f x = 0)
    (h : ∀ (v : V x) (a : ℝ), v ≠ 0 → Eigen g f x v a → |a| < 1) :
    Monotone (fun k : ℕ => divergenceG g (projected g f k) x) := by
  obtain ⟨e,d,_,hd⟩ := eigenbasis g f x
  intro k l hkl
  simp only [div_projected hz hd]
  apply Finset.sum_le_sum
  intro i _
  apply sub_le_sub_left
  have hi := abs_lt.mp (h _ _ (e.ne_zero i) (hd i))
  exact pow_le_pow_of_le_one (by nlinarith [hi.1,hi.2])
    (sub_le_self _ (sq_nonneg _)) (by omega)

variable [CompactSpace M]

theorem projected_uniform (hk : IsKahler g J)

    (h : ∀ x (v : V x) (a : ℝ), v ≠ 0 → Eigen g f x v a → |a| < 1)
    {a : ℝ} (hr : ∀ x ∈ criticalLevel g f a,
      r < (Rk : ℝ) - Module.finrank ℝ (space g f x 0)) :
    ∃ k : ℕ, ∀ x ∈ criticalLevel g f a, r < divergenceG g (projected g f k) x := by
  let U := fun k => {x | r < divergenceG g (projected g f k) x}
  have ho (k : ℕ) : IsOpen (U k) :=
    isOpen_lt continuous_const (Local.divergence_g_contMDiff g (projected g f k)).continuous
  have hu : criticalLevel g f a ⊆ ⋃ k, U k := by
    intro y hy
    obtain ⟨k,hk'⟩ := ((projected_limit hy.1 (h y)).eventually
      (lt_mem_nhds (hr y hy))).exists
    exact mem_iUnion.mpr ⟨k,hk'⟩
  obtain ⟨S,hS⟩ := (criticalLevel_compact hk f a).elim_finite_subcover U ho hu
  refine ⟨S.sup id,fun x hx => ?_⟩
  obtain ⟨k,hkS,hk'⟩ := mem_iUnion₂.mp (hS hx)
  exact lt_of_lt_of_le hk' (projected_mono hx.1 (h x)
    (show k ≤ S.sup id from Finset.le_sup (f := id) hkS))

end AncientKRF.Soliton.Hamiltonian
end
