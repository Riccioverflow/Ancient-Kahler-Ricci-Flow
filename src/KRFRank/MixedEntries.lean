import KRFRank.PairSupport
import KRFRank.HolTraceGeneral

/-! # Estimates on the support of a form in a moving orthonormal frame -/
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


omit [BoundarylessManifold I M] [CompleteSpace E]

omit [I.Boundaryless] [T2Space M] in
theorem abs_mixed_le_entries {f : Fin Rk → TangentSpace I x}
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (hu : weight g x u v = 1) :
    |A u v| ≤ ∑ i, ∑ j, |A (f i) (f j)| := by
  have hi : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (g.inner x (f i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,hf] using hh
  have hdim : Fintype.card (Fin Rk) = Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  let b := basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have hb : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by rwa [hb]
  have hle (w : TangentSpace I x) (hw : g.inner x w w ≤ 1) (i) :
      |g.inner x (f i) w| ≤ 1 := by
    have hsum := parseval_frame ho w
    rw [hb] at hsum
    have h := Finset.single_le_sum (f := fun i => g.inner x (f i) w ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hsum] at h
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hn (w : TangentSpace I x) : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact (g.pos x w hw).le
  unfold weight at hu
  have hu₀ := hle u (by linarith only [hu,hn v])
  have hv₀ := hle v (by linarith only [hu,hn u])
  have hu' := orth_coordinates b ho u
  have hv' := orth_coordinates b ho v
  rw [hb] at hu' hv'
  rw [← hu',← hv']
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  simp only [abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hv₀ _)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (hu₀ _))

omit [I.Boundaryless] in
theorem HorizontalPairs.support_difference
    (h : HorizontalPairs g S) (A B : B₂) {f : Fin Rk → TangentSpace I x}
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

end AncientKRF.TwoPlanes
end
