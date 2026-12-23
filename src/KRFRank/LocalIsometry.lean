import KRFRank.LocalTransport
import KRFRank.LocalSlots
import KRFRank.AnnihilatorExtension
import KRFRank.NullCommutator

/-! # Transporting null bisections and extending their annihilator on open manifolds -/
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

variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

omit [BoundarylessManifold I M] in
theorem LocalPairs.isometry (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b) :
    NullIsometry g J (x := γ 0) (y := γ b)
      (parallelTransportLinearEquivOnIcc g γ (hγ.of_le (by decide)) hb) := by
  refine ⟨parallelTransportLinearEquivOnIcc_inner g γ _ hb,?_,?_⟩
  · intro u
    obtain ⟨U,hu,hU,hj⟩ := transport_line_on hk hγ hb u
    have he := stationary_endpoint hγ hb U hU
    have hf := stationary_endpoint hγ hb _ hj
    rw [hu] at he
    rw [hu] at hf
    rw [← he,← hf]
  intro u v
  obtain ⟨U,hu,hU,_⟩ := transport_line_on hk hγ hb u
  obtain ⟨V,hv,hV,_⟩ := transport_line_on hk hγ hb v
  rw [← hu,← hv,← stationary_endpoint hγ hb U hU,← stationary_endpoint hγ hb V hV]
  exact h.transport hk hγ hb hU hV b ⟨hb.le,le_rfl⟩

section
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [T2Space (TangentBundle I M)]


omit [BoundarylessManifold I M] in
theorem LocalPairs.radial (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) (x : M) :
    ∀ᶠ y in 𝓝 x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y,
      NullIsometry g J (x := x) (y := y) A ∧
      ∀ w, A w = radialTransportSection g x w y := by
  filter_upwards [nearby_radial_paths g x] with y hy
  obtain ⟨γ,hγ,h₀,h₁,hs⟩ := hy
  let W (v : E) (s : ℝ) := radialTransportSection g x v (γ s)
  have hh : ∃ A : TangentSpace I (γ 0) ≃ₗ[ℝ] TangentSpace I (γ 1),
      NullIsometry g J (x := γ 0) (y := γ 1) A ∧ ∀ v : E, A (W v 0) = W v 1 := by
    refine ⟨_,h.isometry hk hγ zero_lt_one,fun v => ?_⟩
    exact (stationary_endpoint (g := g) hγ zero_lt_one (W v) (fun t _ => hs v t)).symm
  have hz (a : E) : radialTransportSection g x a x = a :=
    radialTransportSection_center g x a 0
      (by change ‖(0:E)‖ < _; rw [norm_zero]; exact Geodesic.radialRadius_pos g x)
  let P (p q : M) := ∃ A : TangentSpace I p ≃ₗ[ℝ] TangentSpace I q,
    NullIsometry g J (x := p) (y := q) A ∧
    ∀ v : E, A (radialTransportSection g x v p) = radialTransportSection g x v q
  obtain ⟨A,hA,he⟩ := (congrArg₂ P h₀ h₁).mp hh
  exact ⟨A,hA,fun v => (congrArg A (hz v)).symm.trans (he v)⟩

omit [BoundarylessManifold I M] in
theorem LocalPairs.extend_frame (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) (x : M) (e : Fin Rk → TangentSpace I x)
    (L : TangentSpace I x →L[ℝ] TangentSpace I x) :
    ∃ X Y : Fin Rk → SmoothField I M,
      (∀ i, X i x = e i) ∧ (∀ i, Y i x = L (e i)) ∧
      ∀ᶠ y in 𝓝 x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y,
        NullIsometry g J (x := x) (y := y) A ∧
        (∀ i, X i y = A (e i)) ∧ ∀ i, Y i y = A (L (e i)) := by
  obtain ⟨_,X,_,_,hX⟩ := exists_localized_radial_transport_sections g x e
  obtain ⟨_,Y,_,_,hY⟩ := exists_localized_radial_transport_sections g x (fun i => L (e i))
  have hz (a) : radialTransportSection g x a x = a :=
    radialTransportSection_center g x a 0
      (by change ‖(0:E)‖ < _; rw [norm_zero]; exact Geodesic.radialRadius_pos g x)
  refine ⟨X,Y,fun i => (hX.self_of_nhds i).trans (hz _),
    fun i => (hY.self_of_nhds i).trans (hz _),?_⟩
  filter_upwards [hX,hY,h.radial hk x] with y hx hy ha
  obtain ⟨A,hA,he⟩ := ha
  exact ⟨A,hA,fun i => (hx i).trans (he _).symm,fun i => (hy i).trans (he _).symm⟩
end

section
variable [T2Space (TangentBundle I M)]

omit [BoundarylessManifold I M] in
theorem LocalPairs.extend_annihilator (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) {L : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hl : ∀ u v, bisec (paperRm g x) (J x) u v = 0 → g.inner x v (L u) = 0) :
    ∃ B : B₂, (∀ u v, B x (vec2 u v) = g.inner x v (L u)) ∧
      ∀ y : M, ∀ z w, bisec (paperRm g y) (J y) z w = 0 → B y (vec2 z w) = 0 := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  obtain ⟨X,Y,hx,hy,hn⟩ := h.extend_frame hk x e L
  let Q := frameOperator g X Y
  have ha (w) : Q x w = L w :=
    frameOperator_action (E := E) (g := g) (x := x) (y := x) (X := X) (Y := Y) he (LinearEquiv.refl ℝ (TangentSpace I x)) L (fun _ _ => rfl) hx hy w
  let S := {y : M | ∀ z w, bisec (paperRm g y) (J y) z w = 0 → g.inner y (Q y z) w = 0}
  have hs : S ∈ 𝓝 x := by
    filter_upwards [hn] with y h₁
    obtain ⟨A,hA,hX,hY⟩ := h₁
    intro z w hb
    obtain ⟨u,rfl⟩ := A.surjective z
    obtain ⟨v,rfl⟩ := A.surjective w
    have he' : Q y (A u) = A (L u) := frameOperator_action (E := E) (g := g) (x := x) (y := y) (X := X) (Y := Y) he A L hA.inner hX hY u
    rw [he',hA.inner,g.symm]
    exact hl u v ((hA.null u v).mp hb)
  obtain ⟨χ,hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := x) hs).ex_mem
  let R (y : M) := χ y • Q y
  have hR (U V : SmoothField I M) : ContMDiff I Iᵣ ∞ (fun y => g.inner y (R y (U y)) (V y)) := by
    simp only [R,smul_apply,map_smul,smul_eq_mul]
    exact χ.contMDiff.mul (frameOperator_smooth g X Y U V)
  refine ⟨actionField g R hR,?_,?_⟩
  · intro u v
    rw [actionField_value]
    simp only [R,χ.eq_one,one_smul,ha,g.symm x (L u)]
  intro y z w hb
  rw [actionField_value]
  by_cases h₁ : χ y = 0
  · simp [R,h₁]
  have h₂ : y ∈ S := hχ (subset_closure (show y ∈ Function.support (χ : M → ℝ) from h₁))
  simp only [R,smul_apply,map_smul,smul_eq_mul,h₂ z w hb,mul_zero]

end

omit [BoundarylessManifold I M] in
theorem LocalPairs.transported (h : LocalPairs g (nullPairs g J)) (hk : IsKahler g J)
    (hb : ∀ y : M, ∀ z w, bisec (paperRm g y) (J y) z w = 0 → B y (vec2 z w) = 0) :
    TransportedSlots g (nullSlots g J) B := by
  intro γ hγ z hn
  obtain ⟨U,hu,hU,_⟩ := transport_line_on hk hγ zero_lt_one (z 0)
  obtain ⟨V,hv,hV,_⟩ := transport_line_on hk hγ zero_lt_one (z 1)
  let W := ![U,V]
  have he (t : ℝ) : (fun i => W i t) = vec2 (I := I) (U t) (V t) := by
    funext i; fin_cases i <;> rfl
  have hz : vec2 (I := I) (U 0) (V 0) = z := by
    rw [hu,hv]
    funext i; fin_cases i <;> rfl
  refine ⟨W,(he 0).trans hz,?_,?_⟩
  · intro i; fin_cases i <;> first | exact hU | exact hV
  intro t ht
  have h₀ : bisec (paperRm g (γ 0)) (J (γ 0)) (U 0) (V 0) = 0 := by
    rw [hu,hv]
    exact hn
  have hh := (h.transport hk hγ zero_lt_one hU hV t ht).mpr h₀
  refine ⟨hh,?_⟩
  rw [he,← hz,hb _ _ _ hh,hb _ _ _ h₀]

theorem LocalPairs.commutator (h : LocalPairs g (nullPairs g J)) (hk : IsKahler g J)
    (hb : ∀ y : M, ∀ z w, bisec (paperRm g y) (J y) z w = 0 → B y (vec2 z w) = 0)
    (hn : bisec (paperRm g x) (J x) u v = 0) (a b : TangentSpace I x) :
    let R := riemannOp (metricCov g) x a b
    B x (vec2 (R u) v) + B x (vec2 u (R v)) = 0 := by
  let R := riemannOp (metricCov g) x a b
  let z := vec2 (I := I) u v
  have he := (h.transported hk hb).local_commutator (x := x) (z := z) hn a b
  have hu : Function.update z 0 (R (z 0)) = vec2 (I := I) (R u) v := by
    funext i; fin_cases i <;> rfl
  have hv : Function.update z 1 (R (z 1)) = vec2 (I := I) u (R v) := by
    funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two,hu,hv] at he
  exact he

end AncientKRF.TwoPlanes
end
