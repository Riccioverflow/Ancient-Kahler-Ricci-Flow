import KRFRank.OrderTransport

/-! # Parallelism of the global signed difference of the two plane metrics -/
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
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


variable {b : ℝ}

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem transport_line_on (hk : IsKahler g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b) (u : TangentSpace I (γ 0)) :
    ∃ U : ∀ s, TangentSpace I (γ s), U 0 = u ∧
      (∀ t ∈ Icc 0 b, Stationary g γ U t) ∧
      ∀ t ∈ Icc 0 b, Stationary g γ (fun s => J (γ s) (U s)) t := by
  obtain ⟨δ,hδ,U,hu,hd,hp,hs⟩ :=
    Construction.parallelTransport_section_contMDiffOn_Ioo g γ hγ hb u
  have hi : Icc 0 b ⊆ Ioo (-δ) (b+δ) :=
    fun _ ht => ⟨(neg_neg_of_pos hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
  refine ⟨U,hu,fun t ht => ⟨hd t (hi ht),hp t (hi ht)⟩,fun t ht => ?_⟩
  obtain ⟨hJ,hJ'⟩ := Cover.rotate_along hk U t (hs.contMDiffAt (isOpen_Ioo.mem_nhds (hi ht)))
  refine ⟨?_,?_⟩
  · exact ((contMDiffAt_tangentField_iff (V := fun s => J (γ s) (U s))).mp hJ).2.differentiableAt
      (by simp)
  rw [hJ',hp t (hi ht),map_zero]

theorem ProductSlice.transport_frame (h : ProductSlice g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    {e : Fin 4 → TangentSpace I (γ 0)} (he : ProductAt g J (γ 0) e) :
    ∃ A : Fin 4 → ∀ s, TangentSpace I (γ s), (fun i => A i 0) = e ∧
      (∀ i, ∀ t ∈ Icc 0 b, Stationary g γ (A i) t) ∧
      ∀ t ∈ Icc 0 b, ProductAt g J (γ t) (fun i => A i t) := by
  obtain ⟨U,hu,hU,hU'⟩ := transport_line_on h.kahler hγ hb (e 0)
  obtain ⟨V,hv,hV,hV'⟩ := transport_line_on h.kahler hγ hb (e 2)
  let A := ![U,fun s => J (γ s) (U s),V,fun s => J (γ s) (V s)]
  have eq (s : ℝ) : (fun i => A i s) = lines J (γ s) (U s) (V s) := by
    funext i; fin_cases i <;> rfl
  have he' : lines J (γ 0) (U 0) (V 0) = e := by rw [hu,hv,he.toAdapted.lines_eq]
  refine ⟨A,(eq 0).trans he',?_,fun t ht => ?_⟩
  · intro i
    fin_cases i
    · exact hU
    · exact hU'
    · exact hV
    exact hV'
  rw [eq]
  exact h.frame_transport hγ hU hV hV' (by rwa [he']) t ht

theorem PlaneOrder.parallel (D : PlaneOrder g J) (h : ProductSlice g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    {U V : ∀ s, TangentSpace I (γ s)}
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc 0 b, Stationary g γ V t) :
    ∀ t ∈ Icc 0 b, D.form (γ t) (U t) (V t) = D.form (γ 0) (U 0) (V 0) := by
  obtain ⟨e,he,hd⟩ := D.frame (γ 0)
  obtain ⟨A,h₀,hA,ha⟩ := h.transport_frame hγ hb he
  have h₁ : D.form (γ 0) (A 0 0) (A 0 0) = 1 := by
    have hz : A 0 0 = e 0 := congrFun h₀ 0
    rw [hz,hd,he.toAdapted.contrast_first]
  intro t ht
  rw [D.transport_sign h hγ hA ha h₁ t ht,hd,← h₀]
  simp only [contrast,part,fun i => Stationary.inner_const hγ (hA i) hU t ht,
    fun i => Stationary.inner_const hγ (hA i) hV t ht]

end AncientKRF.TwoPlanes
end
