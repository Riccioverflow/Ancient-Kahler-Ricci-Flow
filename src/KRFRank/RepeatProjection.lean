import KRFRank.BlockGap
import KRFRank.SupportEntries

/-! # A sequence of commuting orthogonal block projections repeats along a subsequence -/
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

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

open Holonomy
open DifferentialGeometry.Geometry.Metric
local notation "Vx" => TangentSpace I x
local notation "EndX" => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Jx" => LinearMap.toContinuousLinearMap (J x)
variable {U : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ}

variable {P Q : TangentSpace I x →L[ℝ] TangentSpace I x}


omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
theorem NullBlock.entry (hp : NullBlock g J (x := x) P)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) :
    g.inner x (P u) v ∈ Icc (-1 : ℝ) 1 := by
  have hn (w : Vx) : 0 ≤ g.inner x w w := by
    by_cases he : w = 0
    · simp [he]
    exact (g.pos x w he).le
  have h₁ := hn (u-P u)
  have h₂ := hn (P u-v)
  have h₃ := hn (P u+v)
  have he : g.inner x u (P u) = g.inner x (P u) (P u) := by rw [hp.symm u (P u),hp.idem]
  simp only [map_sub,sub_apply,map_add,add_apply,hu,hv,g.symm x (P u) u,g.symm x v (P u),he]
    at h₁ h₂ h₃
  constructor <;> linarith

omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
theorem NullBlock.repeat (A : ℕ → EndX) (hp : ∀ i, NullBlock g J (x := x) (A i))
    (hc : ∀ i j u, A i (A j u) = A j (A i u)) :
    ∃ i, ∀ k : ℕ, ∃ j ≥ k, A j = A i := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  let C (k : ℕ) (i j : Fin Rk) := g.inner x (A k (b i)) (b j)
  have hC (k) : C k ∈ Icc (fun _ _ => (-1:ℝ)) (fun _ _ => (1:ℝ)) := by
    have h (i j : Fin Rk) : C k i j ∈ Icc (-1:ℝ) 1 :=
      (hp k).entry (by simp [hb]) (by simp [hb])
    exact ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩
  obtain ⟨L,_,r,hr,he⟩ := isCompact_Icc.tendsto_subseq hC
  have ht : Tendsto (fun k => ∑ i, ∑ j, |C (r k) i j - L i j|) atTop (𝓝 0) := by
    have ht (i j : Fin Rk) : Tendsto (fun k => |C (r k) i j - L i j|) atTop (𝓝 0) := by
      simpa only [sub_self,abs_zero,Function.comp_apply] using
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp he i) j).sub_const (L i j)).abs
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => ht i j
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  refine ⟨r n,fun k => ?_⟩
  let l := max n k
  refine ⟨r l,(le_max_right n k).trans (hr.id_le l),?_⟩
  apply (hp _).eq_of_close (hp _) (hc _ _) (f := fun i => b i) hb
  have hle (i j : Fin Rk) :
      |C (r l) i j - C (r n) i j| ≤ |C (r l) i j - L i j| + |C (r n) i j - L i j| := by
    simpa only [sub_sub_sub_cancel_right] using abs_sub
      (C (r l) i j - L i j) (C (r n) i j - L i j)
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j) ?_
  simp only [Finset.sum_add_distrib]
  linarith only [hn l (le_max_left _ _),hn n le_rfl]

end AncientKRF.TwoPlanes
end
