import KRFRank.BlockSystem

/-! # The global block is constant in parallel frames -/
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


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction


variable {L : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {U V : ∀ t, TangentSpace I (γ t)}

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem stationary_entry_continuous (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : Stationary g γ U t) (hV : Stationary g γ V t) (B : B₂) :
    ContinuousAt (fun s => formAt B (γ s) (U s) (V s)) t := by
  let W : Fin 2 → ∀ t, TangentSpace I (γ t) := ![U,V]
  have hw (i : Fin 2) : Stationary g γ (W i) t := by
    fin_cases i
    · exact hU
    exact hV
  have he (r : ℝ) : (fun i => W i r) = vec2 (I := I) (U r) (V r) := by
    funext i; fin_cases i <;> rfl
  have hd := stationary_derivative B hγ W hw
  simp only [he] at hd
  exact hd.continuousAt

namespace BlockField

def tensor (hl : BlockField g J L) : B₂ := actionField g L hl.smooth

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem value (hl : BlockField g J L) (x : M) (u v : TangentSpace I x) :
    hl.tensor x (vec2 u v) = g.inner x (L x u) v := rfl

variable [CompactSpace M]

omit [BoundarylessManifold I M] in
theorem along (hl : BlockField g J L) (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hc : CommutingBlocks g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc 0 b, Stationary g γ V t) :
    g.inner (γ b) (L (γ b) (U b)) (V b) = g.inner (γ 0) (L (γ 0) (U 0)) (V 0) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g (γ 0)
  obtain ⟨Z,_,dZ,pZ,hZ⟩ := exists_parallel_orthonormal_frame_of_contMDiff g γ
    (N := 2) le_rfl (hγ.of_le (by decide)) hb e he
  have hZ' (i) : ∀ r ∈ Icc 0 b, Stationary g γ (Z i) r := fun r hr =>
    ⟨dZ i r hr,pZ i r hr⟩
  let a (s : ℝ) i j := g.inner (γ s) (L (γ s) (Z i s)) (Z j s)
  let r (s : ℝ) := ∑ i, ∑ j, |a s i j - a 0 i j|
  have hr : ContinuousOn r (Icc 0 b) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    refine (ContinuousOn.sub ?_ continuousOn_const).abs
    intro s hs
    exact (stationary_entry_continuous hγ (hZ' i s hs) (hZ' j s hs) hl.tensor).continuousWithinAt
  have ha (s : ℝ) (hs : s ∈ Icc 0 b) (hp : 0 < s) (hr' : r s < 1) :
      let A := parallelTransportLinearEquivOnIcc g γ (hγ.of_le (by decide)) hp
      ∀ u v, g.inner (γ s) (L (γ s) (A u)) (A v) = g.inner (γ 0) (L (γ 0) u) v := by
    let A := parallelTransportLinearEquivOnIcc g γ (hγ.of_le (by decide)) hp
    have hA := h.isometry hk hγ hp
    let Q := carry A (L (γ 0))
    have hQ := hA.block (hl.block (γ 0))
    have hp' := hl.block (γ s)
    have hv (i) : Z i s = A (Z i 0) :=
      stationary_endpoint hγ hp (Z i) (fun t ht =>
        hZ' i t (Icc_subset_Icc (le_refl (0:ℝ)) hs.2 ht))
    have hm (i j) : g.inner (γ s) (Q (Z i s)) (Z j s) = a 0 i j := by
      unfold Q
      rw [hv,hv,carry_action,hA.inner]
    have heq : L (γ s) = Q := by
      refine hp'.eq_of_close hQ (hc _ _ _ hp' hQ) (f := fun i => Z i s) (hZ s hs) ?_
      simp only [hm]
      exact hr'
    intro A' u v
    change g.inner (γ s) (L (γ s) (A u)) (A v) = _
    rw [heq]
    unfold Q
    rw [carry_action,hA.inner]
  have h₀ : r 0 = 0 := by simp [r]
  have hstep (s) (hs : s ∈ Icc 0 b) (hr' : r s < 1) : r s = 0 := by
    rcases hs.1.eq_or_lt with rfl|hp
    · exact h₀
    have hz (i j) : a s i j = a 0 i j := by
      unfold a
      have hv (i) := stationary_endpoint hγ hp (Z i) (fun t ht =>
        hZ' i t (Icc_subset_Icc (le_refl (0:ℝ)) hs.2 ht))
      rw [hv,hv]
      exact ha s hs hp hr' _ _
    simp [r,hz]
  have h₁ := zero_of_gap isPreconnected_Icc hr hstep (left_mem_Icc.mpr hb.le) h₀
    b (right_mem_Icc.mpr hb.le)
  rw [stationary_endpoint hγ hb U hU,stationary_endpoint hγ hb V hV]
  exact ha b (right_mem_Icc.mpr hb.le) hb (h₁.trans_lt zero_lt_one) _ _

end BlockField


end AncientKRF.TwoPlanes
end
