import KRFRank.HolMaximum
import KRFRank.PairCancel
import KRFRank.PairBasis

/-! # Ricci trace and vertical variation in a unitary frame -/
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

open Filter DifferentialGeometry.RicciFlow

omit [BoundarylessManifold I M] in
theorem hol_homogeneous (hk : IsKahler g J) {c : ℝ}
    (hm : ∀ a, g.inner x a a = 1 → bisec (paperRm g x) (J x) a a ≤ c)
    (z : TangentSpace I x) :
    bisec (paperRm g x) (J x) z z ≤ c * g.inner x z z ^ 2 := by
  have hs := (hk.identities x).hol_scale (paperRm_smul g x)
  by_cases hz : z = 0
  · have he := hs 0 z
    simp only [zero_smul,zero_pow (by decide : 4 ≠ 0),zero_mul] at he
    simp [hz,he]
  obtain ⟨a,ha,h⟩ := unit_scale hz g
  have h₁ := hm _ h
  rw [hs] at h₁
  apply le_of_mul_le_mul_left _ (pow_pos ha 4)
  refine h₁.trans_eq ?_
  simp only [map_smul,smul_apply,smul_eq_mul] at h
  calc
    c = c * (a*(a*g.inner x z z))^2 := by rw [h,one_pow,mul_one]
    _ = _ := by ring

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem pencil_norm (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (ho : g.inner x u v = 0) (r : ℝ) :
    g.inner x (u + r • v) (u + r • v) = 1 + r^2 := by
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hu,hv,ho,g.symm x v u]
  ring

theorem hol_drift (hk : IsKahler g J) {c : ℝ} (hu : g.inner x u u = 1)
    (hc : bisec (paperRm g x) (J x) u u = c)
    (hm : ∀ a, g.inner x a a = 1 → bisec (paperRm g x) (J x) a a ≤ c) :
    ricciDrift g x (vec4 u (J x u) u (J x u)) = -4*c*ricciTensor g x u u := by
  have h₀ : ricPath g x u 0 = u := by simp [ricPath]
  have he := (line_drift hk x u u).add (((length_path g x u).pow 2).const_mul c)
  have ha : IsLocalMin (fun t =>
      metricRm04 g x (vec4 (ricPath g x u t) (J x (ricPath g x u t))
        (ricPath g x u t) (J x (ricPath g x u t))) +
        c * g.inner x (ricPath g x u t) (ricPath g x u t) ^ 2) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [h₀,hu,one_pow,mul_one]
    have hp := hol_homogeneous hk hm (ricPath g x u t)
    simp only [bisec,paperRm,metricRm04StandardAt_apply,metricRm04_apply] at hp hc ⊢
    linarith only [hc,hp]
  have h := ha.hasDerivAt_eq_zero he
  rw [h₀,hu] at h
  norm_num at h
  linarith only [h]

variable {e : Fin 4 → TangentSpace I x}
theorem Adapted.ricci_lines (h : Adapted g J x e) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (z : TangentSpace I x) :
    ricciTensor g x z z = bisec (paperRm g x) (J x) z (e 0) +
      bisec (paperRm g x) (J x) z (e 2) := by
  let a := finCongr hd
  have orth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e (a i)) (e (a j)) = if i = j then 1 else 0 := by
    simp only [h.orth,a.injective.eq_iff]
  have hh := sectional_trace g x z (e ∘ a) orth
  rw [metricRicciAt_apply_eq_ricciTensor] at hh
  simp only [Function.comp_apply] at hh
  have k := hk.identities x
  rw [← hh,a.sum_comp (fun i => paperRm g x z (e i) z (e i)),Fin.sum_univ_four,
    k.b_sectional,k.b_sectional,h.first,h.second]
  ring

theorem hol_max_reaction (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (he : Adapted g J x ![u,J x u,v,J x v])
    (hm : ∀ a, g.inner x a a = 1 → bisec (paperRm g x) (J x) a a ≤
      bisec (paperRm g x) (J x) u u) :
    curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (J x u) u (J x u)) ≤
      (bisec (paperRm g x) (J x) u u)^2 + 2 * (bisec (paperRm g x) (J x) u v)^2 := by
  obtain ⟨b,hb⟩ := he.basis hd
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    rw [hb]
    exact he.orth
  have hu : g.inner x u u = 1 := by simpa using he.orth 0 0
  have hv : g.inner x v v = 1 := by simpa using he.orth 2 2
  have h₁ : g.inner x u v = 0 := by simpa using he.orth 0 2
  have h₂ : g.inner x u (J x v) = 0 := by simpa using he.orth 0 3
  rw [pair_combination g x b ho,hb]
  apply (hk.identities x).hol_reaction_le (paperRm_smul g x)
  · intro r
    rw [← pencil_norm hu hv h₁]
    exact hol_homogeneous hk hm _
  intro r
  rw [← pencil_norm hu ((hk.orthogonal x v v).trans hv) h₂]
  exact hol_homogeneous hk hm _

end AncientKRF.TwoPlanes
end
