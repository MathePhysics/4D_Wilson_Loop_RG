module

public import CoreLean.WilsonLoop.Core.FinerMove
public import CoreLean.WilsonLoop.Core.CauchyConstituents
public import CoreLean.StepUnitCoord
public import CoreLean.LAPermReal

/-!
# The constituents of a term of a finer scale

`prop:finer-moves` and `prop:r-constituents` (Core, `BALABAN_CORE.tex`) for all fields `𝐀` with values in `𝔤^c` whose three
numbers at the scale `n` with the gauge field `U` are less than `t_*`. These fields are an open convex set which is
invariant under the conjugation `𝐀 ↦ 𝐀^*`, and its real points are the fields with values in `𝔤`; so the family of
`TrivTerm.movePair_le` is the family of all these fields.

* `FieldFam`: a function of the pairs which is holomorphic along these fields.
* `FieldFam.norm_sub_le`: `prop:finer-moves` at a background.
* `FieldFam.norm_cauchyConstituent_le`, `FieldFam.norm_cauchyConstituent_le_finer`: `eq:r-constituents` for the function
  `eq:r-constituent`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator NNReal Topology Matrix

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete
  LatticePaths GaugeGroup RelativeAverage CoreLean.WalkFamilies ConjAlgebra RetainedUnit

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The indices of the coordinates of the fields with values in `𝔤^c`. -/
abbrev FIdx (hG : G.LieInput) (S : SeqDom) : Type :=
  Fin 4 × Site (SequenceAverages.N0 S) × Fin (Module.finrank ℝ (HS hG))

/-- The field with the coordinates `w`. -/
def fieldOf (hG : G.LieInput) (S : SeqDom) (w : FIdx hG S → ℂ) : Form1 N (SequenceAverages.N0 S) :=
  fun ν x => ∑ a, w (ν, x, a) • eb hG a

lemma fieldOf_mem (w : FIdx hG S → ℂ) (ν : Fin 4) (x : Fine) : fieldOf hG S w ν x ∈ G.lieC :=
  (G.lieCSubmodule hG).sum_mem fun a _ => (G.lieCSubmodule hG).smul_mem _ (eb_lieC hG a)

lemma exists_fieldOf {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ ν x, A ν x ∈ G.lieC) :
    ∃ w : FIdx hG S → ℂ, fieldOf hG S w = A := by
  refine ⟨fun i => ntr (eb hG i.2.2 * A i.1 i.2.1), ?_⟩
  funext ν x
  have h := sum_eb_lieC hG (hA ν x)
  rw [fieldOf]
  exact h

lemma fieldOf_star (w : FIdx hG S → ℂ) : fieldOf hG S (star w) = fun ν x => (fieldOf hG S w ν x)ᴴ := by
  funext ν x
  simp only [fieldOf, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, eb_herm]
  rfl

lemma fieldOf_lie {w : FIdx hG S → ℂ} (hw : star w = w) (ν : Fin 4) (x : Fine) : fieldOf hG S w ν x ∈ G.lie :=
  GaugeGroup.mem_lie_iff.2 ⟨fieldOf_mem w ν x, by
    have h := congrFun (congrFun (fieldOf_star w) ν) x
    rw [hw] at h; exact h.symm⟩

lemma fieldOf_add (w w' : FIdx hG S → ℂ) : fieldOf hG S (w + w') = fieldOf hG S w + fieldOf hG S w' := by
  funext ν x
  show ∑ a, (w (ν, x, a) + w' (ν, x, a)) • eb hG a = (∑ a, _) + ∑ a, _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => add_smul _ _ _

lemma fieldOf_smul (c : ℂ) (w : FIdx hG S → ℂ) : fieldOf hG S (c • w) = c • fieldOf hG S w := by
  funext ν x
  show ∑ a, (c * w (ν, x, a)) • eb hG a = c • ∑ a, _
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_smul _ _ _

lemma analyticAt_fieldOf (w : FIdx hG S → ℂ) (ν : Fin 4) (x : Fine) :
    AnalyticAt ℂ (fun w => fieldOf hG S w ν x) w :=
  Finset.analyticAt_fun_sum _ fun a _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FIdx hG S => ℂ) (ν, x, a)).analyticAt w).smul analyticAt_const

/-- The numbers of a field are bounded by a multiple of its coordinates. -/
theorem exists_fieldBounds_fieldOf (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : FIdx hG S → ℂ, FieldBounds S X n U β (C * ‖w‖) (fieldOf hG S w) := by
  classical
  have h1 : ∀ i : FIdx hG S, ∃ C, FieldBounds S X n U β C (fieldOf hG S (Pi.single i 1)) := fun i =>
    ⟨_, FieldBounds.self S X n U β _⟩
  choose C hC using h1
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => (hC i).nonneg, fun w => ?_⟩
  have key : ∀ s : Finset (FIdx hG S), FieldBounds S X n U β (∑ i ∈ s, ‖w‖ * C i)
      (fieldOf hG S (∑ i ∈ s, w i • (Pi.single i (1 : ℂ) : FIdx hG S → ℂ))) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have e : fieldOf hG S 0 = 0 := by
        have h := fieldOf_smul (hG := hG) (S := S) 0 0
        rwa [zero_smul, zero_smul] at h
      rw [e]; exact FieldBounds.zero_form S X n U β
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, fieldOf_add, fieldOf_smul]
      exact ((hC i).smul (norm_le_pi_norm w i)).add ih
  have h2 := key Finset.univ
  have e : ∑ i : FIdx hG S, w i • (Pi.single i (1 : ℂ) : FIdx hG S → ℂ) = w := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · show w i * _ = _
      rw [Pi.single_eq_same, mul_one]
    · intro i' _ hne
      show w i' * _ = 0
      rw [Pi.single_eq_of_ne hne.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [e, ← Finset.mul_sum, mul_comm] at h2
  exact h2

/-- The projection of a field onto the fields with values in `𝔤^c`. -/
def projF (hG : G.LieInput) (S : SeqDom) : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ν x => ((JacZ.projC hG (A ν x) : G.lieCSubmodule hG) : Mat)
      map_add' := fun A A' => by
        funext ν x
        show ((JacZ.projC hG (A ν x + A' ν x) : G.lieCSubmodule hG) : Mat) = _
        rw [map_add]; rfl
      map_smul' := fun c A => by
        funext ν x
        show ((JacZ.projC hG (c • A ν x) : G.lieCSubmodule hG) : Mat) = _
        rw [map_smul]; rfl }

omit [NeZero N] in
lemma projF_apply (A : Form1 N (SequenceAverages.N0 S)) (ν : Fin 4) (x : Fine) :
    projF hG S A ν x = ((JacZ.projC hG (A ν x) : G.lieCSubmodule hG) : Mat) := rfl

omit [NeZero N] in
lemma projF_of_mem {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ ν x, A ν x ∈ G.lieC) : projF hG S A = A :=
  funext fun ν => funext fun x => congrArg Subtype.val (JacZ.projC_mem hG ⟨A ν x, hA ν x⟩)

/-- **The function of a field** `𝐀 ↦ f(e^{ia₀𝐀}U, J(e^{ia₀𝐀}U))`, read through the projection onto `𝔤^c`. -/
def moveFn (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (A : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  f (movePair hG U (projF hG S A))

/-- **A function of the pairs which is holomorphic, and bounded by `ϱ`, at the pairs of `e^{ia₀𝐀}U` with its current** for
the fields `𝐀` with values in `𝔤^c` whose numbers at the scale `n` are less than `t_*`. -/
structure FieldFam (hG : G.LieInput) (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β : ℝ)
    (U : Config N (SequenceAverages.N0 S)) (ts : ℝ)
    (𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (ϱ : ℝ) : Prop where
  holo : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ ν x, A ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n U β h A →
    AnalyticAt ℂ (moveFn hG U f) A
  bound : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ ν x, A ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n U β h A →
    ‖f (movePair hG U A)‖ ≤ ϱ
  mem : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ ν x, A ν x ∈ G.lie) → ∀ h < ts, FieldBounds S X n U β h A →
    movePair hG U A ∈ 𝔇

namespace FieldFam

variable {X : Set (Tor (ellT S.L S.mT))} {j n : ℕ} {β : ℝ} {U : Config N (SequenceAverages.N0 S)} {ts : ℝ}
  {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
  {x₀ : Site (SequenceAverages.N0 S)} {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ} {δ : ℝ}

/-- **`prop:finer-moves` at a background**, for every field with numbers less than `t_*`. -/
theorem norm_sub_le (hF : FieldFam hG S X n β U ts 𝔇 f ϱ) (hsimple : G.IsSimple) (hjn : j ≤ n) (hn : n ≤ S.k)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {w₀ : QWeights} {Λ : ℝ} (hw₀ : w₀.Le N Λ) {ϱ' : ℝ} (hf : TrivTerm hG X j β w₀ 𝔇 f ϱ')
    (hg : BoxGeom S X j δ x₀ crd) {tA : ℝ} {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A₀ : Form1 N (SequenceAverages.N0 S)} (hU : GaugeOn G S X n tA U v A₀) {tJ : ℝ}
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k n ^ 3 * ‖current (aC S) hG U μ x‖ ≤ tJ)
    {t : ℝ} (hAt : tA ≤ t) (hJt : tJ ≤ t) (hst : 2 * ts ≤ t) (ht : FinerCond S j n δ Λ t)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ ν x, A ν x ∈ G.lieC) {h : ℝ} (hh : h < ts)
    (hAb : FieldBounds S X n U β h A) :
    ‖f (movePair hG U A) - f (1, 0)‖ ≤ 32 * ϱ' * (Λ * δ * t) ^ 2 / ((S.L : ℝ) ^ (n - j)) ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := exists_fieldBounds_fieldOf hG X n U β
  set Ω : Set (FIdx hG S → ℂ) := {w | ∃ h < ts, FieldBounds S X n U β h (fieldOf hG S w)} with hΩ
  have ho : IsOpen Ω := by
    refine Metric.isOpen_iff.2 fun w ⟨h₁, h1, h2⟩ => ?_
    have hC1 : 0 < C + 1 := by linarith only [hC0]
    refine ⟨(ts - h₁) / (C + 1), div_pos (sub_pos.2 h1) hC1, fun w' hw' => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hC1] at hw'
    refine ⟨h₁ + C * ‖w' - w‖, ?_, ?_⟩
    · have := norm_nonneg (w' - w)
      linarith only [hw', this]
    · have h3 := h2.add (hC (w' - w))
      rwa [← fieldOf_add, add_sub_cancel] at h3
  have hc : Convex ℝ Ω := by
    rintro w ⟨h₁, h1, h2⟩ w' ⟨h₂, h1', h2'⟩ a b ha hb hab
    refine ⟨a * h₁ + b * h₂, ?_, ?_⟩
    · have e2 : ts = a * ts + b * ts := by rw [← add_mul, hab, one_mul]
      rw [e2]
      rcases ha.eq_or_lt with h0 | h0
      · have hb1 : b = 1 := by linarith only [hab, h0]
        rw [← h0, hb1, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul]; exact h1'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h0) (mul_le_mul_of_nonneg_left h1'.le hb)
    · have e : a • w + b • w' = (a : ℂ) • w + (b : ℂ) • w' := rfl
      rw [e, fieldOf_add, fieldOf_smul, fieldOf_smul]
      refine (h2.smul ?_).add (h2'.smul ?_)
      · rw [Complex.norm_real, Real.norm_of_nonneg ha]
      · rw [Complex.norm_real, Real.norm_of_nonneg hb]
  have hst' : ∀ w ∈ Ω, star w ∈ Ω := fun w ⟨h₁, h1, h2⟩ => ⟨h₁, h1, by
    rw [fieldOf_star]; exact h2.conjTranspose hU.hU⟩
  obtain ⟨w, rfl⟩ := exists_fieldOf (hG := hG) hA
  have hana : AnalyticOnNhd ℂ (fun w => f (movePair hG U (fieldOf hG S w))) Ω := fun w ⟨h₁, h1, h2⟩ => by
    have h3 := hF.holo _ (fieldOf_mem w) h₁ h1 h2
    have h4 : AnalyticAt ℂ (fun w => fieldOf hG S w) w :=
      analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun x => analyticAt_fieldOf w ν x
    have h5 : (fun w => f (movePair hG U (fieldOf hG S w))) = (moveFn hG U f) ∘ fun w => fieldOf hG S w := by
      funext w
      show _ = f (movePair hG U (projF hG S (fieldOf hG S w)))
      rw [projF_of_mem (fieldOf_mem w)]
    rw [h5]; exact AnalyticAt.comp h3 h4
  exact hf.movePair_le hsimple hjn hn hβ0 hβ1 hw₀ hg hU hJ hAt hJt hst ht ho hc hst'
    (fun w _ ν x => analyticAt_fieldOf w ν x) (fun w _ => fieldOf_mem w) (fun w _ hwr => fieldOf_lie hwr)
    (fun w ⟨h₁, h1, h2⟩ => h2.mono_h h1.le) hana (fun w ⟨h₁, h1, h2⟩ hwr => hF.mem _ (fieldOf_lie hwr) h₁ h1 h2)
    ⟨h, hh, hAb⟩

/-! ### The constituents -/

variable {H : Form1 N (SequenceAverages.N0 S)} {h c : ℝ} {ζ : Site (SequenceAverages.N0 S) → ℝ}

omit [NeZero N] in
lemma scaleForm_eq (t τ : ℂ) : scaleForm (fun x => t + τ * ζ x) H = t • H + τ • zetaField S ζ H := by
  funext μ x
  show (t + τ * ζ x) • H μ x = t • H μ x + τ • (((ζ x : ℝ) : ℂ) • H μ x)
  rw [add_smul, mul_smul]

/-- The numbers of `(t + τζ)𝓗`. -/
theorem fieldBounds_scaleForm (hn : n ≤ S.k) (hUc : ∀ μ x, U μ x ∈ G.carrier) (hβ1 : β ≤ 1) (hh : 0 < h) (hc0 : 0 ≤ c)
    (hHb : FieldBounds S X n U β h H) (hζ : ZetaBounds S X n c ζ) {t τ : ℂ} (ht : ‖t‖ ≤ 1)
    (hτ : ‖τ‖ < (ts - h) / ((1 + 3 * c) * h)) :
    ∃ h' < ts, FieldBounds S X n U β h' (scaleForm (fun x => t + τ * ζ x) H) := by
  refine ⟨1 * h + ‖τ‖ * ((1 + 3 * c) * h), ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)] at hτ
    linarith only [hτ]
  · rw [scaleForm_eq]
    exact (hHb.smul ht).add ((hHb.zeta hn hUc hβ1 hc0 hζ).smul le_rfl)

omit [NeZero N] in
lemma scaleForm_mem (hH : ∀ ν x, H ν x ∈ G.lieC) (hG : G.LieInput) (w : Site (SequenceAverages.N0 S) → ℂ) (ν : Fin 4)
    (x : Fine) : scaleForm w H ν x ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hH ν x)

/-- **`eq:r-constituents`** for the function `eq:r-constituent`: the estimate of Cauchy, and the estimate of a finer
scale with a bound `K` of the change of `f`. -/
theorem norm_cauchyConstituent_le_of (hF : FieldFam hG S X n β U ts 𝔇 f ϱ) (hn : n ≤ S.k) (hUc : ∀ μ x, U μ x ∈ G.carrier)
    (hβ1 : β ≤ 1) (hh : 0 < h) (hts : h < ts) (hc0 : 0 ≤ c) (hH : ∀ ν x, H ν x ∈ G.lieC)
    (hHb : FieldBounds S X n U β h H) (hζ : ZetaBounds S X n c ζ) (z : ℂ) {K : ℝ}
    (hK : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ ν x, A ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n U β h A →
      ‖f (movePair hG U A) - z‖ ≤ K) :
    ‖cauchyConstituent (moveFn hG U f) ζ H‖ ≤ K / ((ts - h) / ((1 + 3 * c) * h)) := by
  have e : cauchyConstituent (moveFn hG U f) ζ H = cauchyConstituent (fun A => moveFn hG U f A - z) ζ H := by
    unfold cauchyConstituent
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact (deriv_sub_const z).symm
  rw [e]
  refine norm_cauchyConstituent_le (div_pos (sub_pos.2 hts) (by positivity)) (fun t ht τ hτ => ?_) fun t ht τ hτ => ?_
  all_goals
    have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  · obtain ⟨h', h1, h2⟩ := fieldBounds_scaleForm (ts := ts) hn hUc hβ1 hh hc0 hHb hζ ht1 (mem_ball_zero_iff.1 hτ)
    have h3 := hF.holo _ (scaleForm_mem hH hG _) h' h1 h2
    have h4 : AnalyticAt ℂ (fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) τ := by
      have e2 : (fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) = fun τ : ℂ => (t : ℂ) • H + τ • zetaField S ζ H :=
        funext fun τ => scaleForm_eq _ _
      rw [e2]
      exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h5 : AnalyticAt ℂ ((moveFn hG U f) ∘ fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) τ :=
      AnalyticAt.comp h3 h4
    exact (h5.sub analyticAt_const).differentiableAt.differentiableWithinAt
  · obtain ⟨h', h1, h2⟩ := fieldBounds_scaleForm (ts := ts) hn hUc hβ1 hh hc0 hHb hζ ht1 hτ
    have h3 := hK _ (scaleForm_mem hH hG _) h' h1 h2
    show ‖f (movePair hG U (projF hG S _)) - z‖ ≤ K
    rwa [projF_of_mem (scaleForm_mem hH hG _)]

omit [NeZero N] in
/-- `t𝓗` lies in the family for `0 ≤ t ≤ 1`, so that the function is holomorphic there. -/
theorem analyticAt_smul (hF : FieldFam hG S X n β U ts 𝔇 f ϱ) (hts : h < ts) (hH : ∀ ν x, H ν x ∈ G.lieC)
    (hHb : FieldBounds S X n U β h H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (moveFn hG U f) ((t : ℂ) • H) := by
  have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  refine hF.holo _ (fun ν x => (G.lieCSubmodule hG).smul_mem _ (hH ν x)) (1 * h) (by rwa [one_mul]) (hHb.smul ht1)

end FieldFam

end CoreLean.WilsonLoop

end
