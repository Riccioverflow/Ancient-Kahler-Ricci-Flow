import KRFRank.SectionMax

/-! # Openness of a positive lower estimate in space and time -/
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

namespace TwoPlanes
open Harnack.Local
open Harnack Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {x : M} {u v : TangentSpace I x}

set_option maxHeartbeats 980000

set_option backward.isDefEq.respectTransparency false

open Metric


def SectionPositive (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) : Prop :=
  ∃ r > (0:ℝ), SectionLower g J x r

variable [SigmaCompactSpace M] {F : AncientFlow I M}

omit [BoundarylessManifold I M] in
theorem positive_near {P : Type*} [TopologicalSpace P] {τ : P → ℝ} {b : P → M}
    (hk : F.Kahler J) (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q ≤ 0)
    {p : P} {r : ℝ} (hr : 0 < r) (hp : SectionLower (F.S.metric (τ p)) J (b p) r) :
    ∀ᶠ q in 𝓝 p, SectionLower (F.S.metric (τ q)) J (b q) (r/2) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨V,hV⟩ := basis_near (F.S.metric 0) (b p)
  let X := P × E × E
  let a := fun r : X => τ r.1
  let d := fun r : X => b r.1
  let Z := fun r : X => basisMap V (d r) r.2.1
  let W := fun r : X => basisMap V (d r) r.2.2
  let S (q : P) (z : E × E) :=
    normalizedValue (F.S.metric (τ q)) J (b q) (Z (q,z)) (W (q,z))
  have hu : ∀ᶠ q in 𝓝 p, ∀ z ∈ Metric.sphere (0 : E × E) 1, S q z < 1-r/2 := by
    refine (isCompact_sphere (0 : E × E) 1).eventually_forall_of_forall_eventually ?_
    intro z hz
    have hZ : Slot I (p,z) d Z := basis_slot V d (continuous_fst.comp continuous_snd).continuousAt
    have hW : Slot I (p,z) d W := basis_slot V d (continuous_snd.comp continuous_snd).continuousAt
    have ha : Continuous a := hτ.comp continuous_fst
    have hd : Continuous d := hb.comp continuous_fst
    have hn : 0 < weight (F.S.metric (τ p)) (b p) (Z (p,z)) (W (p,z)) :=
      weight_frame_pos (F.S.metric (τ p)) (b p) (L := basisMap V (b p)) hV.self_of_nhds.1 hz
    have he : S p z ≤ 1-r := (div_le_iff₀ (pow_pos hn 2)).mpr (hp _ _)
    have hc : ContinuousAt (fun w : X => S w.1 w.2) (p,z) :=
      normalizedValue_cont hk ha hd (fun r => ht r.1) hZ hW hn
    exact hc.eventually (gt_mem_nhds (show S p z < 1-r/2 by linarith))
  filter_upwards [(hb.continuousAt (x := p)).eventually hV,hu] with q hq hq'
  apply lower_of_values
  rw [sectionValues_param _ _ _ _ (L := basisMap V (b q)) hq]
  rintro _ ⟨z,hz,rfl⟩
  exact (le_sub_iff_add_le.mp (hq' z hz).le)

theorem past_cylinder {X : Type*} [TopologicalSpace X] {x : X} {t : ℝ}
    {P : ℝ → X → Prop} (h : ∀ᶠ q in 𝓝 (t,x), P q.1 q.2) :
    ∃ δ > (0:ℝ), ∃ V ∈ 𝓝 x, ∀ s ∈ Icc (t-δ) t, ∀ y ∈ V, P s y := by
  have hh : {q : ℝ × X | P q.1 q.2} ∈ 𝓝 t ×ˢ 𝓝 x := by rwa [← nhds_prod_eq]
  obtain ⟨A,hA,V,hV,he⟩ := Filter.mem_prod_iff.mp hh
  obtain ⟨l,b,hb,hs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨a,hla,ha⟩ := exists_between hb.1
  have hs : Icc a t ⊆ A := fun _ h => hs' ⟨hla.trans_le h.1,h.2.trans_lt hb.2⟩
  refine ⟨t-a,sub_pos.mpr ha,V,hV,?_⟩
  rw [sub_sub_cancel]
  intro r hr y hy
  exact he (show (r,y) ∈ A ×ˢ V from ⟨hs hr,hy⟩)

omit [BoundarylessManifold I M] in
theorem positive_cylinder (hk : F.Kahler J) {t : ℝ} (ht : t < 0)
    (hp : SectionPositive (F.S.metric t) J x) :
    ∃ δ > (0:ℝ), ∃ η > (0:ℝ), η ≤ 1 ∧ ∃ V ∈ 𝓝 x, ∀ s ∈ Icc (t-δ) t,
      ∀ y ∈ V, SectionLower (F.S.metric s) J y η := by
  obtain ⟨r,hr,h⟩ := hp
  have h₀ : SectionLower (F.S.metric (min t 0)) J x r := by rw [min_eq_left ht.le]; exact h
  have hh : ∀ᶠ q : ℝ × M in 𝓝 (t,x),
      SectionLower (F.S.metric (min q.1 0)) J q.2 (r/2) :=
    positive_near (p := (t,x)) (τ := fun q : ℝ × M => min q.1 0)
      (b := Prod.snd) hk (continuous_fst.min continuous_const) continuous_snd
      (fun q => min_le_right q.1 0) hr h₀
  obtain ⟨δ,hδ,V,hV,he⟩ := past_cylinder (P := fun s y =>
    SectionLower (F.S.metric (min s 0)) J y (r/2)) hh
  refine ⟨δ,hδ,min (r/2) 1,lt_min (half_pos hr) zero_lt_one,
    min_le_right _ _,V,hV,?_⟩
  intro s hs' y hy
  have hh' := he s hs' y hy
  rw [min_eq_left (hs'.2.trans ht.le)] at hh'
  exact hh'.mono (min_le_left _ _)

end TwoPlanes
end AncientKRF
end
