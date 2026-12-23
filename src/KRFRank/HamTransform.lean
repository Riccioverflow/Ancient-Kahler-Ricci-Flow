import KRFRank.HamSpectrum
import KRFRank.HamClosed

/-! # Newton transforms and trace variation of the Hermitian Hessian -/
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


def newton (g : SmoothRiemannianMetric I₁ M) (f : SF) : ℕ → EndF
  | 0 => identity
  | k+1 =>
    let B := compose (newton g f k) (hess g f)
    scalar (normalizedTrace B k) - B

def coef (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) : ℕ → ℝ
  | 0 => 1
  | k+1 => normalizedTrace (compose (newton g f k) (hess g f)) k x

omit [T2Space M] in
theorem newton_succ (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (k : ℕ) (u : V x) :
    newton g f (k+1) x u = coef g f x (k+1) • u - newton g f k x (hess g f x u) := rfl

omit [T2Space M] in
theorem newton_weight {u : V x} {a : ℝ} (hw : Eigen g f x u a) (k : ℕ) :
    newton g f k x u = remove (coef g f x) a k • u := by
  induction k with
  | zero => exact (one_smul ℝ u).symm
  | succ k ih =>
    rw [newton_succ,hw,map_smul,ih,smul_smul,← sub_smul,remove_succ]

omit [T2Space M] in
theorem trace_formula (hd : ∀ i, Eigen g f x (e i) (d i)) : TraceLaw d (coef g f x) := by
  constructor
  · rfl
  intro k
  let A := compose (newton g f k) (hess g f)
  have ha (i) : A x (e i) = (d i * remove (coef g f x) (d i) k) • e i := by
    change newton g f k x (hess g f x (e i)) = _
    rw [(hd i),map_smul,newton_weight (hd i),smul_smul]
  have ht : trace A x = ∑ i, d i * remove (coef g f x) (d i) k := by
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

theorem newton_top (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    {m : ℕ} (hm : Rk = 2*m) (x : M) (v : V x) : newton g f m x v = 0 := by
  obtain ⟨e,d,he,hd⟩ := eigenbasis g f x
  have ht := (trace_formula hd).top (paired hk hs he hd) ((Fintype.card_fin _).trans hm)
  rw [← e.sum_repr v,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,newton_weight (hd i),ht,zero_smul,smul_zero]

theorem hess_dual {a : ℝ} (hw : Eigen g f x u a) (v : V x) :
    g.inner x (hess g f x v) u = a * g.inner x v u := by
  rw [symmetric,hw,map_smul,smul_eq_mul]

theorem newton_dual {a : ℝ} (hw : Eigen g f x u a) (v : V x) (k : ℕ) :
    g.inner x (newton g f k x v) u = remove (coef g f x) a k * g.inner x v u := by
  induction k generalizing v with
  | zero => exact (one_mul _).symm
  | succ k ih =>
    rw [newton_succ,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,ih,hess_dual hw,
      remove_succ]
    ring

theorem cov_product {w : Fin Rk → ℝ}
    (hd : ∀ i, Eigen g f x (e i) (d i))
    (hw : ∀ i, g.inner x (Dg (hess g f) x v (e i)) (e i) = w i) (k : ℕ)
    (hi : ∀ i, g.inner x (Dg (newton g f k) x v (e i)) (e i) =
        diagonal (coef g f x) d w i k) (i : Fin Rk) :
    g.inner x (Dg (compose (newton g f k) (hess g f)) x v (e i)) (e i) =
      w i * remove (coef g f x) (d i) k + d i * diagonal (coef g f x) d w i k := by
  rw [cov_compose,(hd i),map_smul,map_add,add_apply,map_smul,smul_apply,
    smul_eq_mul,hi,newton_dual (hd i),hw]
  ring

theorem newton_variation {w : Fin Rk → ℝ}
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Eigen g f x (e i) (d i))
    (hw : ∀ i, g.inner x (Dg (hess g f) x v (e i)) (e i) = w i) (k : ℕ) :
    (∀ i, g.inner x (Dg (newton g f k) x v (e i)) (e i) = diagonal (coef g f x) d w i k) ∧
      mvfderiv I₁ (normalizedTrace (compose (newton g f k) (hess g f)) k : M → ℝ) x v =
        variation (coef g f x) d w k := by
  have step (j : ℕ) (hj : ∀ i, g.inner x (Dg (newton g f j) x v (e i)) (e i) =
      diagonal (coef g f x) d w i j) :
      mvfderiv I₁ (normalizedTrace (compose (newton g f j) (hess g f)) j : M → ℝ) x v =
        variation (coef g f x) d w j := by
    rw [normalized_derivative he]
    simp_rw [cov_product hd hw j hj]
    rw [variation_rule (trace_formula hd),← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  suffices hh : ∀ i, g.inner x (Dg (newton g f k) x v (e i)) (e i) =
      diagonal (coef g f x) d w i k from ⟨hh,step k hh⟩
  induction k with
  | zero =>
    intro i
    rw [newton,cov_identity]
    simp [Newton.diagonal]
  | succ k ih =>
    intro i
    rw [newton,cov_sub,sub_apply,cov_scalar,step k ih,map_sub,sub_apply,
      map_smul,smul_apply,smul_eq_mul,he,ite_eq_left rfl,mul_one,cov_product hd hw k ih,
      diagonal_step]
    ring

theorem contract_succ (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Eigen g f x (e i) (d i)) (k : ℕ) (u : V x) :
    contraction g (newton g f (k+1)) x u =
      mvfderiv I₁ (normalizedTrace (compose (newton g f k) (hess g f)) k : M → ℝ) x u -
      contraction g (newton g f k) x (hess g f x u) -
      ∑ i, remove (coef g f x) (d i) k * g.inner x (Dg (hess g f) x (e i) u) (e i) := by
  rw [contraction_eq he,contraction_eq he,← contraction_scalar he,newton]
  simp only [cov_sub,sub_apply,cov_compose,map_sub,map_add,add_apply,
    fun i => newton_dual (hd i),Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem contract_zero (hk : IsKahler g J) (hhf : HolField g J (gradG g f)) (k : ℕ) (x : M) (u : V x) :
    contraction g (newton g f k) x u = 0 := by
  obtain ⟨e,d,he,hd⟩ := eigenbasis g f x
  induction k generalizing u with
  | zero =>
    rw [contraction_eq he,newton]
    simp [cov_identity]
  | succ k ih =>
    let e' := e.map (hk.linearEquiv x)
    have he' (i j) : g.inner x (e' i) (e' j) = if i = j then 1 else 0 :=
      (hk.orthogonal x (e i) (e j)).trans (he i j)
    have hd' (i) : Eigen g f x (e' i) (d i) := (hd i).rotate hhf
    let w := fun i => g.inner x (Dg (hess g f) x u (e i)) (e i)
    let P := fun i => remove (coef g f x) (d i) k
    let R := fun z => g.inner x (Dg (hess g f) x z u) z
    have hh : (∑ i, P i * R (e i)) + (∑ i, P i * R (e' i)) =
        2 * variation (coef g f x) d w k := by
      rw [← Finset.sum_add_distrib,variation,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add,mul_comm]
      exact congrArg (· * P i) (closed hk hhf x u (e i)).symm
    have hs := (newton_variation (v := u) (w := w) he hd (fun _ => rfl) k).2
    have h₁ := contract_succ he hd k u
    have h₂ := contract_succ he' hd' k u
    rw [hs,ih,sub_zero] at h₁ h₂
    dsimp only [R,P] at hh
    linarith only [hh,h₁,h₂]

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open EntropyRigidity


def current (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) : VF :=
  ⟨fun x => newton g f k x (gradG g f x),
    (newton g f k).contMDiff.clm_bundle_apply (gradG g f).contMDiff⟩

theorem div_current (hk : IsKahler g J) (hhf : HolField g J (gradG g f))
    (k : ℕ) (x : M) :
    divergenceG g (current g f k) x = 2*((k:ℝ)+1) * coef g f x (k+1) := by
  let A := newton g f k
  let B := compose A (hess g f)
  have hh : lc (current g f k) x = (Dg A x).flip (gradG g f x) + B x := by
    apply ContinuousLinearMap.ext
    intro v
    have hi : Dg A x v (gradG g f x) =
        lc (current g f k) x v - A x (lc (gradG g f) x v) :=
      homBundleCovariantDerivativeGen_apply I₁ M E V E V lc lc A (gradG g f) x v
    exact (eq_sub_iff_add_eq.mp hi).symm
  rw [← divergence_levi_eq,divergence_eq]
  change LinearMap.trace ℝ (V x) (lc (current g f k) x).toLinearMap = _
  rw [hh]
  change LinearMap.trace ℝ (V x)
    (((Dg A x).flip (gradG g f x)).toLinearMap + (B x).toLinearMap) = _
  rw [map_add]
  change contraction g (newton g f k) x (gradG g f x) + trace B x = _
  rw [contract_zero hk hhf,zero_add]
  change trace B x = 2*((k:ℝ)+1)*(trace B x/(2*((k:ℝ)+1)))
  rw [mul_div_cancel₀ _ (by positivity : 2*((k:ℝ)+1) ≠ 0)]

def pairing (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (x : M) : ℝ :=
  g.inner x (gradG g f x) (current g f k x)

omit [T2Space M] in
theorem current_deriv (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (x : M) :
    mvfderiv I₁ (f : M → ℝ) x (current g f k x) = pairing g f k x :=
  (inner_gradientFun g f x (current g f k x)).symm

omit [T2Space M] in
theorem newton_comm (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (x : M) (v : V x) :
    hess g f x (newton g f k x v) = newton g f k x (hess g f x v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [newton_succ,newton_succ,map_sub,map_smul,ih]

omit [T2Space M] in
theorem gradSq_deriv (x : M) (v : V x) :
    mvfderiv I₁ (gradSq g f) x v = 2 * g.inner x (gradG g f x) (hess g f x v) := by
  have hd := (gradG g f).contMDiff.mdifferentiable (by simp) x
  have hi := (leviCivitaConnection_isMetricCompatible g).mvfderiv_inner v hd hd
  change mvfderiv I₁ (gradSq g f) x v = g.inner x (lc (gradG g f) x v) (gradG g f x) +
    g.inner x (gradG g f x) (lc (gradG g f) x v) at hi
  rw [hi,g.symm x (lc (gradG g f) x v),← two_mul]
  rfl

omit [T2Space M] in
theorem square_current (k : ℕ) (x : M) :
    mvfderiv I₁ (gradSq g f) x (current g f k x) =
      2 * (coef g f x (k+1) * gradSq g f x - pairing g f (k+1) x) := by
  rw [gradSq_deriv]
  change 2 * g.inner x (gradG g f x) (hess g f x (newton g f k x (gradG g f x))) =
    2 * (coef g f x (k+1) * g.inner x (gradG g f x) (gradG g f x) -
    g.inner x (gradG g f x) (newton g f (k+1) x (gradG g f x)))
  rw [newton_comm,newton_succ,map_sub,map_smul,smul_eq_mul,sub_sub_cancel]

end AncientKRF.Soliton.Hamiltonian
end
