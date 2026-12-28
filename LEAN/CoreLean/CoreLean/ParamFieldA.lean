module

public import CoreLean.KindsData
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-!
# `prop:parameter-field`: auxiliary statements

The mean value inequality for a sublinear functional (`sublinear_image_sub_le`), analyticity into a
finite-dimensional subspace (`analyticAt_submodule_of_val`), recentring (`analyticAt_of_shift`), the openness of
admissibility along families (`admissible_eventually_move`), and the triple with parameters as one function of
`(s, Φ)` (`paramTripleOps`, `paramTripleOps_eq`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The mean value inequality for a sublinear functional**: if `p` is positively homogeneous and subadditive on a
finite-dimensional real space and `p(g'(t)) ≤ M` on `[0, 1)`, then `p(g(1) - g(0)) ≤ M`. A linear functional
`ℓ ≤ p` with `ℓ(g(1) - g(0)) = p(g(1) - g(0))` (Hahn–Banach, `exists_extension_of_le_sublinear`) reduces it to the
scalar inequality. -/
theorem sublinear_image_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (p : X → ℝ) (p_hom : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c * p x) (p_add : ∀ x y, p (x + y) ≤ p x + p y)
    {g g' : ℝ → X} (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p (g' t) ≤ M) : p (g 1 - g 0) ≤ M := by
  have p0 : p 0 = 0 := by
    have h := p_hom 2 (by norm_num) 0
    rw [smul_zero] at h
    linarith only [h]
  have pneg : ∀ x, 0 ≤ p x + p (-x) := fun x => by
    have h := p_add x (-x)
    rw [add_neg_cancel, p0] at h
    exact h
  set x₀ := g 1 - g 0
  by_cases hx₀ : x₀ = 0
  · rw [hx₀, p0]; exact hM0
  -- a linear functional below `p` which is `p` at `x₀`
  let f : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (K := ℝ) x₀ (p x₀) hx₀
  have hf : ∀ x : f.domain, f x ≤ p x := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hfx : f ⟨c • x₀, hx⟩ = c * p x₀ := by
      simp only [f]
      rw [LinearPMap.mkSpanSingleton'_apply]
      simp only [RingHom.id_apply, smul_eq_mul]
    show f ⟨c • x₀, hx⟩ ≤ p (c • x₀)
    rw [hfx]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have e : c • x₀ = (-c) • (-x₀) := by rw [neg_smul_neg]
      rw [e, p_hom (-c) (by linarith only [hc])]
      nlinarith only [pneg x₀, hc]
    · rw [zero_smul, p0, zero_mul]
    · rw [p_hom c hc]
  obtain ⟨ℓ, hℓf, hℓp⟩ := exists_extension_of_le_sublinear f p p_hom p_add hf
  have hℓx : ℓ x₀ = p x₀ := by
    have h := hℓf ⟨x₀, Submodule.mem_span_singleton_self x₀⟩
    rw [h]
    exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
  -- the scalar mean value inequality for `ℓ ∘ g`
  let L := LinearMap.toContinuousLinearMap ℓ
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => L (g t)) (L (g' t)) t :=
    fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hg t ht)
  have hcont : ContinuousOn (fun t => L (g t)) (Set.Icc 0 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => L (g t)) (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    exact fun t ht => (hd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hbd : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv (fun t => L (g t)) t ≤ M := by
    rw [interior_Icc]
    intro t ht
    rw [(hd t (Set.Ioo_subset_Icc_self ht)).deriv]
    exact (hℓp (g' t)).trans (hM t ht)
  have h := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hcont hdiff hbd 0
    (Set.left_mem_Icc.2 zero_le_one) 1 (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have e : L (g 1) - L (g 0) = ℓ x₀ := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', x₀, map_sub]
  rw [e, hℓx, sub_zero, mul_one] at h
  exact h

/-- **A map into a finite-dimensional subspace is analytic if its values are**: the subspace is complemented by a
continuous projection `P`, and `g = P ∘ (val ∘ g)`. -/
theorem analyticAt_submodule_of_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {p : Submodule ℂ F}
    [FiniteDimensional ℂ p] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → p} {q₀ : E} (h : AnalyticAt ℂ (fun q => (g q : F)) q₀) :
    AnalyticAt ℂ g q₀ := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional p
  have e : g = fun q => P (g q : F) := funext fun q => (hP (g q)).symm
  rw [e]
  exact (P.analyticAt _).comp h

/-- **Analyticity at a point from analyticity of the recentred map at `0`.** -/
theorem analyticAt_of_shift {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup X]
    [NormedSpace ℂ X] {F : W → X} {w₁ : W} (h : AnalyticAt ℂ (fun w => F (w₁ + w)) 0) : AnalyticAt ℂ F w₁ := by
  have e : F = (fun w => F (w₁ + w)) ∘ fun w => w - w₁ := by
    funext w; simp only [Function.comp_apply, add_sub_cancel]
  rw [e]
  exact h.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self w₁)

/-- The family `v + φ(w₁ + w)` is the family `(v + φw₁) + φw`. -/
theorem move_shift {X : Type*} [AddCommGroup X] [Module ℂ X] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (v : X) (φ : W →ₗ[ℂ] X) (w₁ w : W) : v + φ (w₁ + w) = (v + φ w₁) + φ w := by
  rw [map_add, add_assoc]

/-- **Admissibility is open along a family of `𝔤^c`-valued entries** (the local domains are open among these,
`IsLocalDomains`): if the quadruple at `w₁` is admissible on `Y`, so are those near `w₁`. -/
theorem admissible_eventually_move {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hloc : IsLocalDomains G 𝔔) {Y : Set (Site (SequenceAverages.N0 S))} (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (hv : ∀ w, LieCQuad G (v + φ w)) {w₁ : W} (hadm : Admissible hD RW 𝔔 Y (Quad.move U (v + φ w₁))) :
    ∀ᶠ w in nhds w₁, Admissible hD RW 𝔔 Y (Quad.move U (v + φ w)) := by
  have hcv : Continuous fun w : W => v + φ w := continuous_const.add φ.continuous
  have hall : ∀ k : Cube S hM hR × Fin (RW + 1), ∀ᶠ w in nhds w₁,
      (toDomainsDirichlet S hM hR hD).InD k.1 → enl k.1 ((k.2 : ℕ) + 9) ⊆ Y →
        Quad.move U (v + φ w) ∈ 𝔔 k.1 (k.2 : ℕ) := by
    intro k
    by_cases hk : (toDomainsDirichlet S hM hR hD).InD k.1 ∧ enl k.1 ((k.2 : ℕ) + 9) ⊆ Y
    · have h0 := hloc.2 k.1 k.2 U (v + φ w₁) (hv w₁) (hadm k.1 k.2 hk.1 (Nat.le_of_lt_succ k.2.2) hk.2)
      filter_upwards [(hcv.tendsto w₁).eventually h0] with w hw _ _ using hw (hv w)
    · exact Filter.Eventually.of_forall fun w h1 h2 => absurd ⟨h1, h2⟩ hk
  filter_upwards [Filter.eventually_all.mpr hall] with w hw q r hq hr hsub
  exact hw (q, ⟨r, Nat.lt_succ_of_le hr⟩) hq hsub

/-- **The operators with parameters as a triple** (`def:parameter-operators`(ii)): the triple on `Z` whose maps have
the values `H(s)`, `H₀(s)`, `G̃(s)` of the three families, if there is one (`parameter_triple_of_families`); the
triple is determined by these values. -/
def paramTripleOps {G : GaugeGroup N} (hG : G.LieInput) (Zs : Set Torus) (m n : ℕ) (Yc : Set Torus)
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (s : Torus → ℂ) (Φ : Quad S N) :
    RetainedTripleSetOperators (S := S) hG Zs :=
  if h : ∃ op : RetainedTripleSetOperators (S := S) hG Zs,
      (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)) then h.choose
  else ⟨0, 0, 0⟩

/-- Two triples on `Z` with the same values are equal. -/
theorem retainedTripleSetOperators_ext {G : GaugeGroup N} {hG : G.LieInput} {Zs : Set Torus}
    {op op' : RetainedTripleSetOperators (S := S) hG Zs} (hH : ∀ ν, (op.H ν).val = (op'.H ν).val)
    (hH₀ : ∀ ν, (op.H₀ ν).val = (op'.H₀ ν).val) (hg : ∀ g, (op.green g).val = (op'.green g).val) : op = op' := by
  cases op
  cases op'
  congr 1
  · exact LinearMap.ext fun ν => Subtype.ext (hH ν)
  · exact LinearMap.ext fun ν => Subtype.ext (hH₀ ν)
  · exact LinearMap.ext fun g => Subtype.ext (hg g)

/-- **The canonical triple is the triple of `parameter_triple_of_families`** where that triple exists. -/
theorem paramTripleOps_eq {G : GaugeGroup N} {hG : G.LieInput} {Zs : Set Torus} {m n : ℕ} {Yc : Set Torus}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1} {s : Torus → ℂ} {Φ : Quad S N}
    {op : RetainedTripleSetOperators (S := S) hG Zs}
    (hH : ∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν))
    (hH₀ : ∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν))
    (hg : ∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)) :
    paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ = op := by
  have hex : ∃ op : RetainedTripleSetOperators (S := S) hG Zs,
      (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)) := ⟨op, hH, hH₀, hg⟩
  unfold paramTripleOps
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact retainedTripleSetOperators_ext (fun ν => (h1 ν).trans (hH ν).symm) (fun ν => (h2 ν).trans (hH₀ ν).symm)
    (fun g => (h3 g).trans (hg g).symm)

/-- (T1) and (T3) with a constant hold with every larger constant. -/
theorem tripleSetOperatorBounds_mono {G : GaugeGroup N} (hG : G.LieInput) {Z : Set Torus}
    {V : Config N (SequenceAverages.N0 S)} {op : RetainedTripleSetOperators (S := S) hG Z}
    {β B B' θ : ℝ} (hB : 0 < B) (hBB' : B ≤ B') (h : RetainedTripleSetOperatorBounds hG Z V op β B θ) :
    RetainedTripleSetOperatorBounds hG Z V op β B' θ := by
  constructor
  · intro w hw ν hν
    have hn := retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw.1 y).le) ν
    have hm := mul_le_mul_of_nonneg_right hBB' hn
    exact ⟨(h.lift w hw ν hν).1.trans hm, (h.lift w hw ν hν).2.trans hm⟩
  · intro w hw s hs
    have he := h.response w hw s hs
    have hA := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le)
      (op.green (retainedTripleCompress hG Z (retainedTripleSource V s))).val
    have hR := hA.trans (retainedTripleResponseNorm_field_le V w hw.1 β
      (op.green (retainedTripleCompress hG Z (retainedTripleSource V s))).val)
    have hn := nonneg_of_mul_nonneg_right (hR.trans he) hB
    exact he.trans (mul_le_mul_of_nonneg_right hBB' hn)

end WalkFamilies
end CoreLean
