import KRFRank.LocalSlope
import KRFRank.NullParallel

/-! # Parallel invariance of null bisections on arbitrary connected or noncompact ancient flows -/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TP" => TangentPair I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentPair I M)} {m : ℝ}

open DifferentialGeometry.Geometry.Connection.ParallelTransport
variable {γ : ℝ → M} {U V : ∀ t, TangentSpace I (γ t)} {s b : ℝ}

omit [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless] in
theorem LocalPairs.support_difference
    (h : LocalPairs g S) (A B : B₂) {f : Fin Rk → TangentSpace I x}
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0) :
    |pairSupport S A x - pairSupport S B x| ≤
      ∑ i, ∑ j, |formAt A x (f i) (f j) - formAt B x (f i) (f j)| := by
  obtain ⟨u,p,hu,he⟩ := h.support_attained A x
  obtain ⟨v,q,hv,hv'⟩ := h.support_attained B x
  have hl : mixedOn B ⟨x,u,p⟩ ≤ pairSupport S B x := h.le_support B hu
  have hr : mixedOn A ⟨x,v,q⟩ ≤ pairSupport S A x := h.le_support A hv
  have hd (w z : TangentSpace I x) (hw : (⟨x,w,z⟩ : TP) ∈ S) :
      |mixedOn A ⟨x,w,z⟩ - mixedOn B ⟨x,w,z⟩| ≤
        ∑ i, ∑ j, |formAt A x (f i) (f j) - formAt B x (f i) (f j)| :=
    abs_mixed_le_entries hf (formAt A x - formAt B x) (u := w) (v := z) (h.unit _ hw)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (hd v q hv)).1,hr,hv'],
    by linarith only [(abs_le.mp (hd u p hu)).2,hl,he]⟩

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem LocalPairs.support_along (h : LocalPairs g S)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc 0 b, Stationary g γ V t)
    (A : ℝ → B₂)
    (ha : ∀ s v w, formAt (A s) (γ s) v w = g.inner (γ s) (U s) v * g.inner (γ s) (V s) w)
    (hd : ∀ s v w a, metricNabla0S g (A s) (γ s) (vec3 a v w) = 0)
    (t : ℝ) (ht : t ∈ Icc 0 b) :
    pairSupport S (A t) (γ t) = pairSupport S (A 0) (γ 0) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g (γ 0)
  obtain ⟨Z,_,dZ,pZ,hZ⟩ := exists_parallel_orthonormal_frame_of_contMDiff g γ
    (N := 2) le_rfl (hγ.of_le (by decide)) hb e he
  have hZ' (i) : ∀ r ∈ Icc 0 b, Stationary g γ (Z i) r := fun r hr =>
    ⟨dZ i r hr,pZ i r hr⟩
  let f := fun r => pairSupport S (A r) (γ r)
  have hf (s) (hs : s ∈ Icc 0 b) : HasDerivWithinAt f 0 (Icc 0 b) s := by
    let L := fun i j r => formAt (A s) (γ r) (Z i r) (Z j r)
    have hL (i j) : HasDerivAt (L i j) 0 s :=
      normal_entry_derivative hγ (hZ' i s hs) (hZ' j s hs) (hd s)
    have h₀ := h.support_curve (hγ.mdifferentiable (by simp) s)
      (B := A s) (fun u z v => hd s u z v)
    refine derivative_comparison (h := fun r => pairSupport S (A s) (γ r)) L rfl h₀ hL ?_
    intro r hr
    have heq (i j) : L i j s = formAt (A r) (γ r) (Z i r) (Z j r) := by
      unfold L
      rw [ha,ha,Stationary.inner_const hγ hU (hZ' i) s hs,
        Stationary.inner_const hγ hV (hZ' j) s hs,Stationary.inner_const hγ hU (hZ' i) r hr,
        Stationary.inner_const hγ hV (hZ' j) r hr]
    simp only [heq]
    exact h.support_difference (A s) (A r) (f := fun i => Z i r) (hZ r hr)
  refine (convex_Icc (0:ℝ) b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := f) (fun s hs => (hf s hs).differentiableWithinAt) ?_ ht ⟨le_rfl,hb.le⟩
  intro s hs
  rw [(hf s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hb s hs)]
  simp

omit [BoundarylessManifold I M] in
theorem LocalPairs.detect (h : LocalPairs g (nullPairs g J)) (hk : IsKahler g J)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (hB : ∀ z w, formAt B x z w = g.inner x u z * g.inner x v w) :
    bisec (paperRm g x) (J x) u v = 0 ↔ 1/2 ≤ pairSupport (nullPairs g J) B x := by
  constructor
  · intro hz
    let a := Real.sqrt (1/2)
    have ha : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
    have hm : (⟨x,a • u,a • v⟩ : TP) ∈ nullPairs g J := by
      change weight g x (a • u) (a • v) = 1 ∧
        bisec (paperRm g x) (J x) (a • u) (a • v) = 0
      rw [weight_scale,weight,hu,hv,ha,scale_bisection hk,hz]
      norm_num
    apply le_trans _ (h.le_support B hm)
    change 1/2 ≤ formAt B x (a • u) (a • v)
    rw [hB,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hu,hv,mul_one,← pow_two,ha]
  intro hs
  obtain ⟨z,w,hw,he⟩ := h.support_attained B x
  change formAt B x z w = _ at he
  rw [← he,hB] at hs
  exact mixed_equality hk hu hv z w hw.1 hw.2 hs

omit [BoundarylessManifold I M] in
theorem LocalPairs.unit_transport (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc 0 b, Stationary g γ V t)
    (hu : g.inner (γ 0) (U 0) (U 0) = 1) (hv : g.inner (γ 0) (V 0) (V 0) = 1)
    (s : ℝ) (hs : s ∈ Icc 0 b) :
    bisec (paperRm g (γ s)) (J (γ s)) (U s) (V s) = 0 ↔
      bisec (paperRm g (γ 0)) (J (γ 0)) (U 0) (V 0) = 0 := by
  have hu' := (Stationary.inner_const hγ hU hU s hs).trans hu
  have hv' := (Stationary.inner_const hγ hV hV s hs).trans hv
  choose A ha hd using fun r => normal_mixed_form g (γ r) (U r) (V r)
  rw [h.detect hk hu' hv' (ha s),h.detect hk hu hv (ha 0),
    h.support_along hγ hb hU hV A ha hd s hs]

omit [BoundarylessManifold I M] in
theorem LocalPairs.transport (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc 0 b, Stationary g γ V t)
    (s : ℝ) (hs : s ∈ Icc 0 b) :
    bisec (paperRm g (γ s)) (J (γ s)) (U s) (V s) = 0 ↔
      bisec (paperRm g (γ 0)) (J (γ 0)) (U 0) (V 0) = 0 := by
  have hz (W : ∀ t, TangentSpace I (γ t)) (hW : ∀ t ∈ Icc 0 b, Stationary g γ W t)
      (hw : W 0 = 0) : W s = 0 := by
    by_contra hn
    have hp := g.pos _ _ hn
    rw [Stationary.inner_const hγ hW hW s hs,hw,map_zero] at hp
    exact lt_irrefl _ hp
  have hzero (y : M) (w : TangentSpace I y) : bisec (paperRm g y) (J y) 0 w = 0 := by
    simpa using (hk.identities y).bisec_smul (paperRm_smul g y) 0 (0 : TangentSpace I y) w
  by_cases hu : U 0 = 0
  · rw [hz U hU hu,hu,hzero,hzero]
  by_cases hv : V 0 = 0
  · rw [hz V hV hv,hv,(hk.identities (γ s)).b_symm,(hk.identities (γ 0)).b_symm,hzero,hzero]
  obtain ⟨c,hc,hc'⟩ := unit_scale hu g
  obtain ⟨d,hd,hd'⟩ := unit_scale hv g
  have he := h.unit_transport hk hγ hb (U := fun r => c • U r) (V := fun r => d • V r)
    (fun t ht => (hU t ht).smul c) (fun t ht => (hV t ht).smul d) hc' hd' s hs
  simpa only [scale_bisection hk,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),hc.ne',hd.ne',
    false_or] using he

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M}

theorem null_parallel_local (hk : F.Kahler J) (hb : F.HasBK J) {t : ℝ} (ht : t < 0)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hd : 0 < b)
    (hU : ∀ r ∈ Icc 0 b, Stationary (F.S.metric t) γ U r)
    (hV : ∀ r ∈ Icc 0 b, Stationary (F.S.metric t) γ V r)
    (s : ℝ) (hs : s ∈ Icc 0 b) :
    bisec (paperRm (F.S.metric t) (γ s)) (J (γ s)) (U s) (V s) = 0 ↔
      bisec (paperRm (F.S.metric t) (γ 0)) (J (γ 0)) (U 0) (V 0) = 0 :=
  (local_nullPairs hk hb ht).transport (hk t ht.le) hγ hd hU hV s hs

end AncientKRF.TwoPlanes
end
