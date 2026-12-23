import KRFRank.PastData

/-! # Controlling the tests and jet energy at arbitrary curvature scale -/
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

namespace Harnack.Past
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]

def system (h : DataOnPast S J) (a : ℝ) :
    TestSystem (TangentSpace I : M → Type _) where
  g t x := ip (S.metric t) x
  J := J
  D t x := blocks S (clock a t) (h.kahler t) x
  euclidean t x := euclidean (h.kahler t) x
  positive t x := (S.metric t).pos x

theorem system_compatible (h : DataOnPast S J) (a t : ℝ) (x : M) :
    Compatible ((system h a).D t x) (J x) :=
  blocks_compatible S (clock a t) (h.kahler t) x

theorem system_nonneg (h : DataOnPast S J) (a t : ℝ) (x : M)
    (w v : TangentSpace I x) :
    let D := (system h a).D t x
    0 ≤ D.K w v w v + D.K (J x w) v (J x w) v := by
  let D := (system h a).D t x
  have k : D.K (J x w) v (J x w) v = D.K w (J x v) w (J x v) :=
    congrArg (fun B : Form (TangentSpace I x) => B v v) (D.rotated_B (system_compatible h a t x) w)
  change 0 ≤ D.K w v w v + D.K (J x w) v (J x w) v
  rw [k]
  change 0 ≤ kForm (S.metric t) x w v w v + kForm (S.metric t) x w (J x v) w (J x v)
  have hk := (h.kahler t).identities x
  rw [kForm_eval,kForm_eval,← hk.b_sectional]
  exact ((complexBK_iff hk).mp (h.bk t x)) w v

section
variable [NeZero (Module.finrank ℝ E)]

theorem point_bounds (h : DataOnPast S J) {a t : ℝ} (ht : a < t)
    (x : M) {K B : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hr : rmNorm (S.metric t) x ≤ K) (hc : Coeff (S.metric t) x B) :
    RawBounds ((system h a).D t x) (ip (S.metric t) x) (t-a)⁻¹ (size N K B) := by
  let g := S.metric t
  let e := smoothOrthoFrameBasis g x
  have he (i j : Idx) : g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hj := h.kahler t
  have hwc (w : TangentSpace I x) (hw : ip g x w w = 1) : Controlled e w 1 := by
    rw [ip_eval] at hw
    dsimp only [g] at hw
    simpa only [hw,Real.sqrt_one] using controlled hj e he w
  have c := hc.bounds e he
  have a2 : (N:ℝ)^2 * B ≤ size N K B := by
    unfold size
    linarith only [show 0 ≤ (N:ℝ)^3 * B + (N:ℝ)^4 * K + N*((N:ℝ)^4*K) + N + 1 by positivity]
  have a3 : (N:ℝ)^3 * B ≤ size N K B := by
    unfold size
    linarith only [show 0 ≤ (N:ℝ)^2 * B + (N:ℝ)^4 * K + N*((N:ℝ)^4*K) + N + 1 by positivity]
  have a4 : (N:ℝ)^4 * rmNorm g x ≤ size N K B := by
    refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
    unfold size
    linarith only [show 0 ≤ (N:ℝ)^2 * B + (N:ℝ)^3 * B + N*((N:ℝ)^4*K) + N + 1 by positivity]
  have a5 : N * ((N:ℝ)^4 * rmNorm g x) ≤ size N K B := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
      (by positivity)).trans ?_
    unfold size
    linarith only [show 0 ≤ (N:ℝ)^2 * B + (N:ℝ)^3 * B + (N:ℝ)^4 * K + N + 1 by positivity]
  refine ⟨by unfold size; positivity,?_,?_,?_⟩
  · intro w hw
    have m := bound_two (hwc w hw) (mBar g x) c.2
    rw [Fintype.card_fin] at m
    have m' := abs_le.mp (m.trans a2)
    have p : 0 ≤ ricciTensor g x w w := by
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ricci_nonneg hj x (h.bk t x) w
    have p' := (ricci_bound_unit hj e he hw).trans a5
    have h0 := inv_nonneg.mpr (sub_nonneg.mpr ht.le)
    change -_ ≤ mForm (clock a t) g x w w ∧ mForm (clock a t) g x w w ≤ _
    rw [mForm_decompose g x w ht]
    constructor
    · exact m'.1.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) p))
    · linarith only [m'.2,mul_le_mul_of_nonneg_left p' h0,mul_nonneg h0 p]
  · intro w v hw
    have m := bound_three (hwc w hw) (controlled hj e he v) (pForm g x) c.1
    rw [Fintype.card_fin] at m
    exact m.trans (mul_le_mul_of_nonneg_right a3 (Real.sqrt_nonneg _))
  · intro w v hw
    exact (k_vector hj e he hw v).trans
      (mul_le_mul_of_nonneg_right a4 ((euclidean hj x).nonneg v))
end

def EnergyBound (S : SolutionFamily (I := I) (M := M)) (C : ℝ) : Prop :=
  ∀ (t : ℝ) (x : M) (τ : ℝ), ∃ e : Module.Basis Idx ℝ (TangentSpace I x),
    (∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0) ∧
    jetEnergy (S.metric t) x e τ ≤ C * (1 + τ⁻¹^2)

theorem energy_frame (h : DataOnPast S J) {K C : ℝ} (hk : 0 ≤ K)
    (hK : ∀ t x, rmNorm (S.metric t) x ≤ K)
    (hc : 2*(N:ℝ)*(((N:ℝ)^2*K)^2 + 1) ≤ C) : EnergyBound S C := by
  intro t x τ
  let d := (N:ℝ)^2*K
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨e,u,he,hu,hn,htr⟩ := (h.kahler t).ricci_eigenframe x (h.bk t x)
  refine ⟨e,he,?_⟩
  rw [energy_eq _ _ _ u he hu]
  have hr : metricScalarAt (S.metric t) x ≤ d :=
    (scalar_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hK t x) (sq_nonneg _))
  calc
    _ ≤ ∑ _i : Idx, 2 * (d^2+1) * (1+τ⁻¹^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have b : u i ≤ d :=
        (Finset.single_le_sum (f := u) (fun j _ => hn j) (Finset.mem_univ i)).trans
          (htr.trans_le hr)
      nlinarith only [pow_le_pow_left₀ (hn i) b 2, sq_nonneg (τ⁻¹),
        sq_nonneg (u i-τ⁻¹/2), mul_nonneg (sq_nonneg d) (sq_nonneg (τ⁻¹))]
    _ = 2*(N:ℝ)*(d^2+1)*(1+τ⁻¹^2) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

variable [NeZero (Module.finrank ℝ E)]

theorem system_bounds (h : DataOnPast S J) {a b : ℝ} (ha : a ≤ 0) :
    ∃ C : ℝ, EnergyBound S C ∧ 0 ≤ C ∧ ∀ t ∈ Ioc a (b+1), ∀ x,
      TestBounds ((system h a).D t x) (J x) (ip (S.metric t) x) (t-a)⁻¹ C := by
  obtain ⟨K,hk,hr⟩ := h.bounded
  obtain ⟨B,hb,hc⟩ := h.shi a ha
  let c := 8 * size N K B
  have hc' : 0 ≤ c := by unfold c size; positivity
  let d := 2*(N:ℝ)*(((N:ℝ)^2*K)^2+1)
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨c+d,energy_frame h hk hr (le_add_of_nonneg_left hc'),add_nonneg hc' hd,?_⟩
  intro t ht x
  have hu : 0 ≤ (t-a)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ht.1.le)
  have hh : TestBounds ((system h a).D t x) (J x) (ip (S.metric t) x) (t-a)⁻¹ c :=
    (point_bounds h ht.1 x hk hb (hr t x) (hc t ht.1.le x)).tests
      hu (euclidean (h.kahler t) x) (system_compatible h a t x) (system_nonneg h a t x)
  have hle := le_add_of_nonneg_right (a := c) hd
  refine ⟨add_nonneg hc' hd,?_,?_,fun w v hw hv => (hh.spatial w v hw hv).trans hle⟩
  · exact fun w z hw => le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hle) (by positivity))
      (hh.lower w z hw)
  intro w z hw
  exact (hh.upper w z hw).trans (mul_le_mul_of_nonneg_right hle
    (add_nonneg (by positivity) ((system h a).euclidean t x |>.nonneg z)))

end Harnack.Past
end AncientKRF
end
