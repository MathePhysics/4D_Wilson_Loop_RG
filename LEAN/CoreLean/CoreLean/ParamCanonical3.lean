module

public import CoreLean.ParamCanonical
public import CoreLean.ParamFieldA
public import CoreLean.ParamCanonical2

@[expose] public section

/-!
# The Lipschitz bound of the canonical solution

At the base point of a family with the conclusions of `prop:triple-set`, the canonical solution `tripleSolCan` is the
reconstructed solution of the conclusions at the data `ν` and forces `f` with `‖H₀ν‖ ≤ a₅`, `‖f‖ ≤ a₅/4` (by the
uniqueness clauses). Along the segment between two pairs `(𝔟', 𝔣')`, `(𝔟, 𝔣)` its derivative is bounded in every
weighted norm of a rate `θ/2` by `C₇(‖w(𝔟 - 𝔟')‖ + ‖𝔣 - 𝔣'‖_w)`, and the mean value inequality for the (sublinear)
response norm gives `tripleSolCan_lipschitz` (the core, proof of `prop:parameter-field`, "(iii), (v), and (vii)": the
bound `eq:triple-solution-decay` applied along the segment and integrated).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete Transports Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}

/-- The layer norm is subadditive. -/
theorem retainedTripleSetLayerNorm_add_le' (Z : Set (Tor (ellT S.L S.mT))) (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y)
    (ν ν' : Rows[Z]) :
    retainedTripleSetLayerNorm Z w (ν + ν') ≤ retainedTripleSetLayerNorm Z w ν + retainedTripleSetLayerNorm Z w ν' := by
  have hfin : ∀ g : Rows[Z], BddAbove {t | ∃ c : retainedTripleSetRows Z, t = retainedAverageLayerWeight S w (-1) c.val * ‖g c‖} :=
    fun g => by
      have : {t | ∃ c : retainedTripleSetRows Z, t = retainedAverageLayerWeight S w (-1) c.val * ‖g c‖} =
          Set.range fun c : retainedTripleSetRows Z => retainedAverageLayerWeight S w (-1) c.val * ‖g c‖ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
      rw [this]; exact (Set.finite_range _).bddAbove
  unfold retainedTripleSetLayerNorm
  refine Real.sSup_le ?_ (add_nonneg (retainedTripleSetLayerNorm_nonneg Z w hw ν)
    (retainedTripleSetLayerNorm_nonneg Z w hw ν'))
  rintro _ ⟨c, rfl⟩
  have hwc : 0 ≤ retainedAverageLayerWeight S w (-1) c.val :=
    mul_nonneg (hw _) (Real.rpow_nonneg c.val.ac_pos.le _)
  calc retainedAverageLayerWeight S w (-1) c.val * ‖(ν + ν') c‖
      ≤ retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖ + retainedAverageLayerWeight S w (-1) c.val * ‖ν' c‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hwc
    _ ≤ _ := add_le_add (le_csSup (hfin ν) ⟨c, rfl⟩) (le_csSup (hfin ν') ⟨c, rfl⟩)

/-- **The Lipschitz bound of the canonical solution in the data**, in every weighted norm of a rate `θ/2`, and the force, for
two data with values in `𝔤^c` with `B‖ν‖ ≤ a₅` and `‖H₀ν‖ < a₅`, and two forces with `‖𝔣‖ < a₅/4`. -/
theorem tripleSolCan_lipschitz (hFP : RetainedTripleSetFixedPointsAt hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B) {w : Bp S → ℝ}
    (hw : landauWeightOfRate (θ / 2) w) {𝔟 𝔟' : Rows[Z]} (h𝔟L : ∀ c, 𝔟 c ∈ G.lieC) (h𝔟L' : ∀ c, 𝔟' c ∈ G.lieC)
    (hB1 : B * retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟 ≤ a₅)
    (hB2 : B * retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟' ≤ a₅)
    (hH1 : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val < a₅)
    (hH2 : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟').val < a₅) {𝔣 𝔣' : Space[hG,Z]}
    (hf1 : landauFieldNorm (V q₀) (fun _ => 1) 𝔣.val < a₅ / 4)
    (hf2 : landauFieldNorm (V q₀) (fun _ => 1) 𝔣'.val < a₅ / 4) (hB0 : 0 ≤ B) (hC₇ : 0 ≤ C₇) :
    retainedTripleResponseNorm (V q₀) w β
      (tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟 𝔣 -
        tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟' 𝔣').val ≤
      C₇ * (retainedTripleSetLayerNorm Z w (𝔟 - 𝔟') + retainedTripleResponseNorm (V q₀) w β (𝔣 - 𝔣').val) := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B with ha₃
  obtain ⟨D, -, hFPD⟩ := hFP
  have hFPD' := hFPD
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFPD'
  obtain ⟨-, -, -, F, hF, -, hsol⟩ := hFPD'
  -- the reconstructed solution of the conclusions
  let Sol : Rows[Z] × Space[hG,Z] → Space[hG,Z] := fun x =>
    F (q₀, (op q₀).H₀ x.1, x.2) + (op q₀).H₀ x.1 -
      (op q₀).H (D (q₀, retainedTripleCompress hG Z (F (q₀, (op q₀).H₀ x.1, x.2) + (op q₀).H₀ x.1).val))
  -- it is the canonical solution where `‖H₀ν‖ ≤ a₅` and `‖f‖ ≤ a₅/4`
  have heq : ∀ (ν : Rows[Z]) (f : Space[hG,Z]), landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ ν).val ≤ a₅ →
      landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4 →
      tripleSolCan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ ν f = Sol (ν, f) := by
    intro ν f hν hf
    obtain ⟨-, -, hFb, hFfix, -⟩ := hF ((op q₀).H₀ ν) f hν hf
    have hsum : landauFieldNorm (V q₀) (fun _ => 1)
        (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν).val ≤ 2 * a₅ := by
      have h := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one)
        (F (q₀, (op q₀).H₀ ν, f)).val ((op q₀).H₀ ν).val
      have e : (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν).val =
          (F (q₀, (op q₀).H₀ ν, f)).val + ((op q₀).H₀ ν).val := rfl
      rw [e]
      linarith only [h, hFb, hν]
    have hu : u[(retainedTripleCompress hG Z (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν).val : Space[hG,Z]).val]
        < a₃ := by
      rw [retainedTripleCompress_self]
      exact (u_le_landauFieldNorm (V q₀) _).trans_lt (hsum.trans_lt (by linarith only [h4, ha₅]))
    have hgerm := tripleDcan_germ_base hFPD hu
    have hFcan := tripleFcan_eq_of hFPD ha₅ h4 hν hf (F (q₀, (op q₀).H₀ ν, f)) hFb
      ((tripleFixedMapCan_eq_of_germ (by
        rw [← retainedTripleCompress_self hG Z (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν)] at hgerm
        simpa only [retainedTripleCompress_self] using hgerm)).symm.trans hFfix)
    have hDc := tripleDcan_eq_base hFPD
      (A := retainedTripleCompress hG Z (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν).val) hu.le
    rw [← ha₃] at hDc
    unfold tripleSolCan
    dsimp only
    rw [hFcan, hDc]
  -- the segment from `(𝔟', 𝔣')` to `(𝔟, 𝔣)`, and its data in the ball where the two solutions agree
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ → Rows[Z], ν = fun t => ((1 - t : ℝ) : ℂ) • 𝔟' + ((t : ℝ) : ℂ) • 𝔟 := ⟨_, rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → Space[hG,Z], φ = fun t => ((1 - t : ℝ) : ℂ) • 𝔣' + ((t : ℝ) : ℂ) • 𝔣 :=
    ⟨_, rfl⟩
  have hνL : ∀ t c, ν t c ∈ G.lieC := fun t c => by
    rw [hνdef]
    have h1 := (GaugeGroup.mem_lieCSubmodule hG).2 (h𝔟L' c)
    have h2 := (GaugeGroup.mem_lieCSubmodule hG).2 (h𝔟L c)
    exact (GaugeGroup.mem_lieCSubmodule hG).1
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
  have hn1 : ∀ t : ℝ, ‖((1 - t : ℝ) : ℂ)‖ = |1 - t| := fun t => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hn2 : ∀ t : ℝ, ‖((t : ℝ) : ℂ)‖ = |t| := fun t => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hconv : ∀ {x y : ℝ} (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → |1 - t| * x + |t| * y = (1 - t) * x + t * y :=
    fun t ht => by rw [abs_of_nonneg (by linarith only [ht.2]), abs_of_nonneg ht.1]
  -- a convex combination of two numbers below `b` is below `b`
  have hcomb : ∀ {x y b : ℝ} (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → x < b → y < b → (1 - t) * x + t * y < b := by
    intro x y b t ht hx hy
    have k1 : (1 - t) * x ≤ (1 - t) * b := mul_le_mul_of_nonneg_left hx.le (by linarith only [ht.2])
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst h0; linarith only [hx]
    · have k3 : t * y < t * b := mul_lt_mul_of_pos_left hy hpos
      linarith only [k1, k3]
  have hHν : ∀ t ∈ Set.Icc (0 : ℝ) 1, landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν t)).val < a₅ := by
    intro t ht
    have e : ((op q₀).H₀ (ν t)).val = ((1 - t : ℝ) : ℂ) • ((op q₀).H₀ 𝔟').val + ((t : ℝ) : ℂ) • ((op q₀).H₀ 𝔟).val := by
      simp only [hνdef, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
    rw [e]
    refine (landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) _ _).trans_lt ?_
    refine (add_le_add (landauFieldNorm_smul_le (V q₀) (fun _ => 1) _ _)
      (landauFieldNorm_smul_le (V q₀) (fun _ => 1) _ _)).trans_lt ?_
    rw [hn1, hn2, hconv t ht]
    exact hcomb t ht hH2 hH1
  have hφn : ∀ t ∈ Set.Icc (0 : ℝ) 1, landauFieldNorm (V q₀) (fun _ => 1) (φ t).val < a₅ / 4 := by
    intro t ht
    have e : (φ t).val = ((1 - t : ℝ) : ℂ) • 𝔣'.val + ((t : ℝ) : ℂ) • 𝔣.val := by
      simp only [hφdef, Submodule.coe_add, Submodule.coe_smul]
    rw [e]
    refine (landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) _ _).trans_lt ?_
    refine (add_le_add (landauFieldNorm_smul_le (V q₀) (fun _ => 1) _ _)
      (landauFieldNorm_smul_le (V q₀) (fun _ => 1) _ _)).trans_lt ?_
    rw [hn1, hn2, hconv t ht]
    exact hcomb t ht hf2 hf1
  have hBν : ∀ t ∈ Set.Icc (0 : ℝ) 1, B * retainedTripleSetLayerNorm Z (fun _ => 1) (ν t) ≤ a₅ := by
    intro t ht
    have h := retainedTripleSetLayerNorm_add_le' Z (fun _ => 1) (fun _ => zero_le_one)
      (((1 - t : ℝ) : ℂ) • 𝔟') (((t : ℝ) : ℂ) • 𝔟)
    rw [← show ν t = ((1 - t : ℝ) : ℂ) • 𝔟' + ((t : ℝ) : ℂ) • 𝔟 by rw [hνdef]] at h
    rw [retainedTripleSetLayerNorm_smul, retainedTripleSetLayerNorm_smul, hn1, hn2, hconv t ht] at h
    calc B * retainedTripleSetLayerNorm Z (fun _ => 1) (ν t)
        ≤ B * ((1 - t) * retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟' +
            t * retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟) := mul_le_mul_of_nonneg_left h hB0
      _ = (1 - t) * (B * retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟') +
            t * (B * retainedTripleSetLayerNorm Z (fun _ => 1) 𝔟) := by ring
      _ ≤ (1 - t) * a₅ + t * a₅ := add_le_add (mul_le_mul_of_nonneg_left hB2 (by linarith only [ht.2]))
            (mul_le_mul_of_nonneg_left hB1 ht.1)
      _ = a₅ := by ring
  have hc1 : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
  have hνc : Continuous ν := by
    rw [hνdef]
    exact (hc1.smul continuous_const).add (Complex.continuous_ofReal.smul continuous_const)
  have hφc : Continuous φ := by
    rw [hφdef]
    exact (hc1.smul continuous_const).add (Complex.continuous_ofReal.smul continuous_const)
  have hev : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ t' in 𝓝 t,
      landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν t')).val ≤ a₅ ∧
        landauFieldNorm (V q₀) (fun _ => 1) (φ t').val ≤ a₅ / 4 := by
    intro t ht
    have hc : Continuous fun t' : ℝ => landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν t')).val :=
      (landauFieldNorm_one_continuous (V q₀)).comp
        (continuous_subtype_val.comp ((LinearMap.continuous_of_finiteDimensional (op q₀).H₀).comp hνc))
    have hc' : Continuous fun t' : ℝ => landauFieldNorm (V q₀) (fun _ => 1) (φ t').val :=
      (landauFieldNorm_one_continuous (V q₀)).comp (continuous_subtype_val.comp hφc)
    exact (((hc.tendsto t).eventually_lt_const (hHν t ht)).and
      ((hc'.tendsto t).eventually_lt_const (hφn t ht))).mono fun _ h => ⟨h.1.le, h.2.le⟩
  -- the derivative along the segment
  have hseg : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (a b : X) (t : ℝ),
      HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) • a + ((t : ℝ) : ℂ) • b) (b - a) t := by
    intro X _ _ a b t
    have h1 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) t :=
      (((hasDerivAt_id t).const_sub 1).ofReal_comp).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t := (hasDerivAt_id t).ofReal_comp
    refine ((h1.smul_const a).add (h2.smul_const b)).congr_deriv ?_
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    abel
  have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (ν t, φ t)) (𝔟 - 𝔟', 𝔣 - 𝔣') t := by
    intro t
    rw [hνdef, hφdef]
    exact (hseg 𝔟' 𝔟 t).prodMk (hseg 𝔣' 𝔣 t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => tripleSolCan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ (ν t) (φ t))
      (fderiv ℂ Sol (ν t, φ t) (𝔟 - 𝔟', 𝔣 - 𝔣')) t := by
    intro t ht
    obtain ⟨hsolan, -, -⟩ := hsol (ν t) (φ t) (hνL t) (hBν t ht) (hφn t ht).le
    have hSol : AnalyticAt ℂ Sol (ν t, φ t) := hsolan.comp (analyticAt_const.prod analyticAt_id)
    have hcomp := (hSol.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hpath t)
    have hev' : (fun t : ℝ => tripleSolCan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ (ν t) (φ t)) =ᶠ[𝓝 t]
        (Sol ∘ fun t : ℝ => (ν t, φ t)) := by
      filter_upwards [hev t ht] with t' ht'
      exact heq _ _ ht'.1 ht'.2
    exact hcomp.congr_of_eventuallyEq hev'
  -- the mean value inequality for the response norm
  have hw0 : ∀ y, 0 < w y := hw.1
  have hL𝔟 : ∀ c, (𝔟 - 𝔟') c ∈ G.lieC := fun c => by
    have h1 := (GaugeGroup.mem_lieCSubmodule hG).2 (h𝔟L c)
    have h2 := (GaugeGroup.mem_lieCSubmodule hG).2 (h𝔟L' c)
    exact (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.sub_mem _ h1 h2)
  have hr0 : 0 ≤ retainedTripleResponseNorm (V q₀) w β (𝔣 - 𝔣').val :=
    (landauFieldNorm_nonneg (V q₀) w (fun y => (hw0 y).le) _).trans
      (retainedTripleResponseNorm_field_le (V q₀) w hw0 β _)
  have hMVT := CoreLean.WalkFamilies.sublinear_image_sub_le
    (fun A : Space[hG,Z] => retainedTripleResponseNorm (V q₀) w β A.val)
    (fun c hc A => by
      show retainedTripleResponseNorm (V q₀) w β ((c • A : Space[hG,Z]) : Forms) = _
      rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul]
      exact retainedTripleResponseNorm_real_smul (V q₀) w β hc A.val)
    (fun A A' => retainedTripleResponseNorm_add_le (V q₀) w hw0 β A.val A'.val) hderiv
    (mul_nonneg hC₇ (add_nonneg (retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw0 y).le) (𝔟 - 𝔟')) hr0))
    (fun t ht => by
      obtain ⟨-, -, hd⟩ := hsol (ν t) (φ t) (hνL t) (hBν t (Set.Ioo_subset_Icc_self ht))
        (hφn t (Set.Ioo_subset_Icc_self ht)).le
      have h := hd w hw (𝔟 - 𝔟') (𝔣 - 𝔣') hL𝔟
      dsimp only at h
      exact h)
  have e1 : ν 1 = 𝔟 := by simp only [hνdef, sub_self, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]
  have e0 : ν 0 = 𝔟' := by simp only [hνdef, sub_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
  have f1 : φ 1 = 𝔣 := by simp only [hφdef, sub_self, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]
  have f0 : φ 0 = 𝔣' := by simp only [hφdef, sub_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
  simp only [e1, e0, f1, f0] at hMVT
  exact hMVT

/-- **The canonical solution vanishes at `(0, 0)`** (`sol(q₀, 0, 0) = 0` of the conclusions). -/
theorem tripleSolCan_zero (hFP : RetainedTripleSetFixedPointsAt hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 0 0 = 0 := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B with ha₃
  obtain ⟨D, -, hFPD⟩ := hFP
  have hFPD' := hFPD
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFPD'
  obtain ⟨-, -, -, F, hF, hsol0, -⟩ := hFPD'
  let Sol : Rows[Z] × Space[hG,Z] → Space[hG,Z] := fun x =>
    F (q₀, (op q₀).H₀ x.1, x.2) + (op q₀).H₀ x.1 -
      (op q₀).H (D (q₀, retainedTripleCompress hG Z (F (q₀, (op q₀).H₀ x.1, x.2) + (op q₀).H₀ x.1).val))
  have heq : ∀ (ν : Rows[Z]) (f : Space[hG,Z]), landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ ν).val ≤ a₅ →
      landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4 →
      tripleSolCan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ ν f = Sol (ν, f) := by
    intro ν f hν hf
    obtain ⟨-, -, hFb, hFfix, -⟩ := hF ((op q₀).H₀ ν) f hν hf
    have hsum : landauFieldNorm (V q₀) (fun _ => 1)
        (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν).val ≤ 2 * a₅ := by
      have h := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one)
        (F (q₀, (op q₀).H₀ ν, f)).val ((op q₀).H₀ ν).val
      have e : (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν).val =
          (F (q₀, (op q₀).H₀ ν, f)).val + ((op q₀).H₀ ν).val := rfl
      rw [e]
      linarith only [h, hFb, hν]
    have hu : u[(retainedTripleCompress hG Z (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν).val : Space[hG,Z]).val]
        < a₃ := by
      rw [retainedTripleCompress_self]
      exact (u_le_landauFieldNorm (V q₀) _).trans_lt (hsum.trans_lt (by linarith only [h4, ha₅]))
    have hgerm := tripleDcan_germ_base hFPD hu
    have hFcan := tripleFcan_eq_of hFPD ha₅ h4 hν hf (F (q₀, (op q₀).H₀ ν, f)) hFb
      ((tripleFixedMapCan_eq_of_germ (by
        rw [← retainedTripleCompress_self hG Z (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν)] at hgerm
        simpa only [retainedTripleCompress_self] using hgerm)).symm.trans hFfix)
    have hDc := tripleDcan_eq_base hFPD
      (A := retainedTripleCompress hG Z (F (q₀, (op q₀).H₀ ν, f) + (op q₀).H₀ ν).val) hu.le
    rw [← ha₃] at hDc
    unfold tripleSolCan
    dsimp only
    rw [hFcan, hDc]
  have h00 : landauFieldNorm (V q₀) (fun _ => 1) (0 : Forms) = 0 := by
    have h1 := landauFieldNorm_smul_le (V q₀) (fun _ => 1) 0 (0 : Forms)
    rw [zero_smul, norm_zero, zero_mul] at h1
    exact le_antisymm h1 (landauFieldNorm_nonneg (V q₀) (fun _ => 1) (fun _ => zero_le_one) 0)
  have h0 : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 0).val ≤ a₅ := by
    rw [map_zero, ZeroMemClass.coe_zero, h00]
    exact ha₅.le
  have h0' : landauFieldNorm (V q₀) (fun _ => 1) (0 : Space[hG,Z]).val ≤ a₅ / 4 := by
    rw [ZeroMemClass.coe_zero, h00]
    linarith only [ha₅]
  rw [heq 0 0 h0 h0']
  exact hsol0

end CoreLean.WalkLocal
