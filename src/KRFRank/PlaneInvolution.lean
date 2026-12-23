import KRFRank.OrderParallel

/-! # The orthogonal involution defined by the ordered complex planes -/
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


open TensorNabla.Regularity Continuation
open Filter Set
open scoped Topology
local notation "VF" => ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)
local notation "ℝ₁" => 𝓘(ℝ,ℝ)
variable {e : Fin 4 → TangentSpace I x}


def signPlane (i : Fin 4) : ℝ := if firstPlane i then 1 else -1

theorem signPlane_sq (i : Fin 4) : signPlane i * signPlane i = 1 := by
  unfold signPlane
  split <;> norm_num

omit [CompleteSpace E] [BoundarylessManifold I M] [T2Space M] [I.Boundaryless]
    [FiniteDimensional ℝ E] in
theorem inner_ext (g : SmoothRiemannianMetric I M) (x : M) {z w : TangentSpace I x}
    (he : ∀ a, g.inner x a z = g.inner x a w) : z = w := by
  by_contra hn
  have hp := g.pos x (z-w) (sub_ne_zero.mpr hn)
  rw [map_sub,he,sub_self] at hp
  exact lt_irrefl _ hp

omit [CompleteSpace E] [BoundarylessManifold I M] [T2Space M] [I.Boundaryless]
    [FiniteDimensional ℝ E] in
theorem Adapted.inner_ext (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    {z w : TangentSpace I x} (hm : ∀ i, g.inner x (e i) z = g.inner x (e i) w) :
    z = w := by
  have hz := he.coordinates hd z
  simp only [hm] at hz
  exact hz.symm.trans (he.coordinates hd w)

namespace PlaneOrder
variable (D : PlaneOrder g J)
def reflect (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  let e := (D.frame x).choose
  (g.inner x (e 0)).smulRight (e 0) + (g.inner x (e 1)).smulRight (e 1) -
    ((g.inner x (e 2)).smulRight (e 2) + (g.inner x (e 3)).smulRight (e 3))

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]

theorem reflect_inner (x : M) (u v : TangentSpace I x) :
    g.inner x u (D.reflect x v) = D.form x u v := by
  rw [(D.frame x).choose_spec.2]
  simp only [reflect,add_apply,sub_apply,
    ContinuousLinearMap.smulRight_apply,map_sub,map_add,map_smul,smul_eq_mul,contrast,part]
  simp only [g.symm x u]
  ring

theorem reflect_frame (he : ProductAt g J x e) (hf : D.form x = contrast g x e)
    (i : Fin 4) (v : TangentSpace I x) :
    g.inner x (e i) (D.reflect x v) = signPlane i * g.inner x (e i) v := by
  rw [D.reflect_inner,hf]
  fin_cases i <;> norm_num [contrast,part,he.orth,signPlane,firstPlane]

theorem involutive (hd : Module.finrank ℝ E = 4) (x : M) (v : TangentSpace I x) :
    D.reflect x (D.reflect x v) = v := by
  obtain ⟨f,he,hf⟩ := D.frame x
  apply he.toAdapted.inner_ext hd
  intro i
  rw [D.reflect_frame he hf,D.reflect_frame he hf,← mul_assoc,signPlane_sq,one_mul]

theorem isometry (hd : Module.finrank ℝ E = 4) (x : M) (u v : TangentSpace I x) :
    g.inner x (D.reflect x u) (D.reflect x v) = g.inner x u v := by
  obtain ⟨f,he,hf⟩ := D.frame x
  rw [D.reflect_inner,hf]
  have hs (z w : TangentSpace I x) : contrast g x f z w = contrast g x f w z := by
    unfold contrast part
    ring
  rw [hs,← hf,← D.reflect_inner,D.involutive hd,g.symm]

theorem commutes (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (x : M) (v : TangentSpace I x) : D.reflect x (J x v) = J x (D.reflect x v) := by
  obtain ⟨f,he,hf⟩ := D.frame x
  have h₀ (a b : TangentSpace I x) (heq : b = J x a) (w : TangentSpace I x) :
      g.inner x a (J x w) = -g.inner x b w ∧ g.inner x b (J x w) = g.inner x a w := by
    have h := hk.orthogonal x a (J x w)
    rw [hk.square,map_neg] at h
    rw [heq]
    exact ⟨h.symm,hk.orthogonal x a w⟩
  apply he.toAdapted.inner_ext hd
  intro i
  rw [D.reflect_frame he hf]
  fin_cases i <;> norm_num [signPlane,firstPlane]
  · rw [(h₀ _ _ he.first _).1,(h₀ _ _ he.first _).1,D.reflect_frame he hf]
    norm_num [signPlane,firstPlane]
  · rw [(h₀ _ _ he.first _).2,(h₀ _ _ he.first _).2,D.reflect_frame he hf]
    norm_num [signPlane,firstPlane]
  · rw [(h₀ _ _ he.second _).1,(h₀ _ _ he.second _).1,D.reflect_frame he hf]
    norm_num [signPlane,firstPlane]
  rw [(h₀ _ _ he.second _).2,(h₀ _ _ he.second _).2,D.reflect_frame he hf]
  norm_num [signPlane,firstPlane]

end PlaneOrder
end AncientKRF.TwoPlanes
end
