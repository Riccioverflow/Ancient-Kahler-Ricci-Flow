import KRFSphere.GraphInvariant

/-! # Covariance of the graph equation across the equator -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F} {K : Operator F} {J : StructureMap F}

variable {q : ℂ →L[ℝ] F} {L : Operator F} {J' : StructureMap F} {a : ℂ}

def changeFrame (a : ℂ) (v : Space F) : Space F := (a * v.1, v.2)

def Overlap (J J' : StructureMap F) : Prop :=
  ∀ w, w ≠ 0 → ∀ y : F, ‖y‖ ≤ 1 → ∀ v,
    J (invChart w,y) (changeFrame (-(4/w^2)) v) =
      changeFrame (-(4/w^2)) (J' (w,y) v)

theorem residual_change (he : ∀ v, K (changeFrame a v) = changeFrame a (L v))
    (hp : ∀ c, q c = p (a*c)) (b : ℂ) :
    residual K p (a*b) = residual L q b := by
  rw [residual_apply,residual_apply,← hp b]
  change (K (changeFrame a (b,q b))).2 - p (K (changeFrame a (b,q b))).1 = _
  rw [he,hp (L (b,q b)).1]
  rfl

theorem anti_change (he : ∀ v, K (changeFrame a v) = changeFrame a (L v))
    (hp : ∀ c, q c = p (a*c)) :
    anti (residual (L-standard) q) = conj a • anti (residual (K-standard) p) := by
  have ht : ∀ v, (K-standard : Operator F) (changeFrame a v) =
      changeFrame a ((L-standard : Operator F) v) := by
    intro v
    rw [sub_apply,sub_apply,he]
    apply Prod.ext
    · change a * (L v).1 - I * (a*v.1) = a * ((L v).1 - I*v.1)
      ring
    rfl
  rw [anti,← residual_change ht hp,← residual_change ht hp,mul_one,anti_scalar]
  rfl

theorem Overlap.matches (h : Overlap J J') (X : Graph F) :
    Matches normalForm (rhs (equation J) X.u) (rhs (equation J') X.v) := by
  intro z hz
  have he : X.v =ᶠ[𝓝 z] X.u ∘ invChart := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    rw [X.hm y hy,one_smul,Function.comp_apply]
  have hu : ‖X.v z‖ ≤ 1 := (norm_fst_le (jet X.v z)).trans (X.bv.1 z)
  have hi := (invChart_hasDeriv hz).complexToReal_fderiv
  have hp (c : ℂ) : fderiv ℝ X.v z c =
      fderiv ℝ X.u (invChart z) (-(4/z^2)*c) := by
    rw [he.fderiv_eq,fderiv_comp z (X.hu.differentiable (by decide) _) hi.differentiableAt,hi.fderiv]
    rfl
  have ha := anti_change (h z hz (X.v z) hu) hp
  have he' : X.v z = X.u (invChart z) := he.eq_of_nhds
  rw [he'] at ha
  change (1/4:ℝ) • (I • anti (residual (J' (z,X.v z) - standard) (fderiv ℝ X.v z))) =
    normalForm z • ((1/4:ℝ) • (I • anti
      (residual (J (invChart z,X.u (invChart z)) - standard) (fderiv ℝ X.u (invChart z)))))
  rw [he',ha,normalForm,formWeight,one_mul,smul_comm I (conj _),smul_comm (1/4:ℝ) (conj _)]

end AncientKRF.Sphere.Dolbeault
end
