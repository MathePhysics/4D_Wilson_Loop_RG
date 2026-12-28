module

public import CoreLean.WilsonLoop.Core.AdPositive
public import CoreLean.WilsonLoop.Core.StepInnerSystem
public import CoreLean.WilsonLoop.Core.MeanBounds

@[expose] public section

/-!
# The mean of the inner integral at the arguments of a boundary term

Core, `prop:inner-pairs` and the proof of `thm:step-density` ("The rotations and the boundary fields"): the terms of the inner integral are defined at a pair and an outer
field if the mean `ã(b)` is at most `⅓t` and its part in `i𝔤` at most `η`. Here both are bounded at the outer field `σ(r, h)` of a rotation and a boundary field.

* `RepArgs.norm_outerAt_sub_conjTranspose_le`: the part in `i𝔤` of `σ(r, h)` is of the order `θφ + g⁻¹δ`.
* `ActStep.norm_localMean_im_le`: the part in `i𝔤` of the mean at a pair whose quadruples `q_s`, `|s| < R`, are admissible, for an outer field with values in `𝔤^c`.
* `RepArgs.norm_mean_le`, `RepArgs.norm_mean_im_le`: the two bounds at the arguments.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

section Mix

variable {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom}

omit [NeZero N] in
theorem starQ_starQ (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) :
    starQ (starQ v) = v := by
  unfold starQ
  simp only [Matrix.conjTranspose_conjTranspose]

/-- The coordinates of `q_t` in the forms. -/
theorem liftQ_mixW (t : ℂ) (w : QuadCoord hG (S := T)) :
    liftQ hG (mixW hG t w) = (1 / 2 : ℂ) • (liftQ hG w + starQ (liftQ hG w)) + (t / 2) • (liftQ hG w - starQ (liftQ hG w)) := by
  have h : liftQ hG (stW hG w) = starQ (liftQ hG w) := liftQ_projQ hG (lieCQuad_starQ (lieCQuad_liftQ hG w))
  unfold mixW
  rw [map_add, map_smul, map_smul, map_add, map_sub, h]

/-- **The quadruple `q_t` is real** for an imaginary parameter `t`. -/
theorem conj_pt_mixW {U : Config N (SequenceAverages.N0 T)} (hU : ∀ μ x, U μ x ∈ G.carrier) (w : QuadCoord hG (S := T)) {t : ℂ} (ht : (starRingEnd ℂ) t = -t) :
    (pt hG U (mixW hG t w)).conj = pt hG U (mixW hG t w) := by
  have h1 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, Complex.conj_ofNat]
  have h2 : (starRingEnd ℂ) (t / 2) = -(t / 2) := by rw [map_div₀, ht, Complex.conj_ofNat, neg_div]
  have h3 : starQ (liftQ hG w - starQ (liftQ hG w)) = -(liftQ hG w - starQ (liftQ hG w)) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (starQ (liftQ hG w)), starQ_add, starQ_smul, starQ_starQ, map_neg, map_one, neg_one_smul, neg_one_smul]
    abel
  have h : starQ (liftQ hG (mixW hG t w)) = liftQ hG (mixW hG t w) := by
    rw [liftQ_mixW, starQ_add, starQ_smul, starQ_smul, h1, h2, starQ_add, starQ_starQ, h3, smul_neg, neg_smul, neg_neg, add_comm (starQ _)]
  unfold pt
  rw [conj_move, conjCfg_of_gauge hU, h]

end Mix

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {r : ℝ}

/-- **The part in `i𝔤` of the mean** (`lem:mean-admissible`(ii)) at a pair whose quadruples `q_s`, `|s| < R`, are admissible on `X_r(b)`, for an outer field with values in
`𝔤^c` whose part in `i𝔤` is at most `ε`. -/
theorem norm_localMean_im_le (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
    (w : QuadCoord hG (S := TT)) {c : LBond (TT)} {R : ℝ} (hR : 1 < R)
    (hadm : ∀ s : ℂ, ‖s‖ < R → Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) (pt hG U (mixW hG s w)))
    {f : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lieC) {t₁ t₂ ε D : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hε : 0 ≤ ε)
    (h1 : ∀ c', (TT).dF (cm c) (cm c') < D → ‖f c'‖ ≤ t₁) (h2 : ∀ c', ‖f c'‖ ≤ t₂) (h3 : ∀ c', ‖f c' - (f c')ᴴ‖ ≤ 2 * ε) :
    ‖A.localMean Sb r (pt hG U w) f c - (A.localMean Sb r (pt hG U w) f c)ᴴ‖ ≤
      2 * (F.meanBd (TT) CD * (t₁ + Real.exp (-(F.δI / 8 * D)) * t₂) / R) + 2 * (F.meanBd (TT) CD * (ε + Real.exp (-(F.δI / 8 * D)) * ε)) := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have hadm₁ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) (pt hG U w) := by
    have := hadm 1 (by rwa [norm_one])
    rwa [mixW_one] at this
  -- the two parts of the outer field
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : LBond (TT) → Mat, f₁ = fun c' => (1 / 2 : ℂ) • (f c' + (f c')ᴴ) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f₂ : LBond (TT) → Mat, f₂ = fun c' => (-Complex.I / 2) • (f c' - (f c')ᴴ) := ⟨_, rfl⟩
  have hs : ∀ c', (f c')ᴴ ∈ G.lieC := fun c' => GaugeGroup.conjTranspose_mem_lieC (hf c')
  have hI : star (-Complex.I / 2) = Complex.I / 2 := by
    rw [Complex.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofNat]
  have h12 : star (1 / 2 : ℂ) = 1 / 2 := by rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
  have m₁ : ∀ c', f₁ c' ∈ G.lie := fun c' => GaugeGroup.mem_lie_iff.2 ⟨by
    rw [hf₁]
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).add_mem (hf c') (hs c')), by
    rw [hf₁]
    change ((1 / 2 : ℂ) • (f c' + (f c')ᴴ))ᴴ = (1 / 2 : ℂ) • (f c' + (f c')ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, h12, add_comm]⟩
  have m₂ : ∀ c', f₂ c' ∈ G.lie := fun c' => GaugeGroup.mem_lie_iff.2 ⟨by
    rw [hf₂]
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hf c') (hs c')), by
    rw [hf₂]
    change ((-Complex.I / 2) • (f c' - (f c')ᴴ))ᴴ = (-Complex.I / 2) • (f c' - (f c')ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, hI]
    module⟩
  have n₁ : ∀ c', ‖f₁ c'‖ ≤ ‖f c'‖ := fun c' => by
    rw [hf₁]
    refine (norm_smul_le _ _).trans ?_
    have k := norm_add_le (f c') (f c')ᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at k
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith only [k]
  have n₂ : ∀ c', ‖f₂ c'‖ ≤ ε := fun c' => by
    rw [hf₂]
    refine (norm_smul_le _ _).trans ?_
    rw [show ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 by rw [norm_div, norm_neg, Complex.norm_I]; norm_num]
    linarith only [h3 c']
  have e : f = f₁ + Complex.I • f₂ := funext fun c' => by
    rw [hf₁, hf₂]
    change f c' = (1 / 2 : ℂ) • (f c' + (f c')ᴴ) + Complex.I • ((-Complex.I / 2) • (f c' - (f c')ᴴ))
    rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]
    module
  have ea : A.localMean Sb r (pt hG U w) f c = A.localMean Sb r (pt hG U w) f₁ c + Complex.I • A.localMean Sb r (pt hG U w) f₂ c :=
    (A.localMean_hasSum hγr hSb hr1 hadm₁ f).unique (((A.localMean_hasSum hγr hSb hr1 hadm₁ f₁).add
      ((A.localMean_hasSum hγr hSb hr1 hadm₁ f₂).const_smul Complex.I)).congr_fun fun ι => by
        have k := congrFun ((map_add (A.meanK Sb ι.1 (pt hG U w)) f₁ (Complex.I • f₂)).trans (congrArg _ (map_smul (A.meanK Sb ι.1 (pt hG U w)) Complex.I f₂))) c
        rw [← e] at k
        exact k)
  -- the line of the quadruples
  obtain ⟨v, hv⟩ : ∃ v, v = (1 / 2 : ℂ) • (liftQ hG w + starQ (liftQ hG w)) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ContinuousLinearMap.toSpanSingleton ℂ ((-Complex.I / 2) • (liftQ hG w - starQ (liftQ hG w))) := ⟨_, rfl⟩
  have hl : ∀ z : ℂ, v + φ z = liftQ hG (mixW hG (-Complex.I * z) w) := fun z => by
    rw [liftQ_mixW, hv, hφ, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, show z * (-Complex.I / 2) = -Complex.I * z / 2 by ring]
  have hz : ∀ z : ℂ, ‖z‖ < R → ‖-Complex.I * z‖ < R := fun z h => by rwa [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have k1 := A.norm_localMean_sub_conjTranspose_le (Sb := Sb) (r := r) (c := c) (f := f₁) hγr hSb U v φ (fun z => by rw [hl]; exact lieCQuad_liftQ hG _) hR
    (fun z h => by rw [hl]; exact hadm _ (hz z h)) (fun x _ => by
      rw [hl]
      exact conj_pt_mixW hG hU w (by rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_mul, neg_neg])) m₁
    (B := F.meanBd (TT) CD * (t₁ + Real.exp (-(F.δI / 8 * D)) * t₂)) fun z h => by
      rw [hl]
      exact A.norm_localMean_le hγr hSb ht₁ ht₂ (fun c' _ hd => (n₁ c').trans (h1 c' hd)) (fun c' _ => (n₁ c').trans (h2 c')) (hadm _ (hz z h))
  rw [hl, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], mixW_one] at k1
  have k2 := A.norm_localMean_le (Sb := Sb) (r := r) (D := D) hγr hSb hε hε (fun c' _ _ => n₂ c') (fun c' _ => n₂ c') hadm₁
  have k3 : (A.localMean Sb r (pt hG U w) f₂ c)ᴴ ∈ G.lieC := GaugeGroup.conjTranspose_mem_lieC ((A.localMean_mem hγr hSb hr1 hadm₁).1 fun c' => G.lie_subset_lieC (m₂ c'))
  rw [ea, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I]
  have e2 : A.localMean Sb r (pt hG U w) f₁ c + Complex.I • A.localMean Sb r (pt hG U w) f₂ c -
      ((A.localMean Sb r (pt hG U w) f₁ c)ᴴ + -Complex.I • (A.localMean Sb r (pt hG U w) f₂ c)ᴴ) =
      (A.localMean Sb r (pt hG U w) f₁ c - (A.localMean Sb r (pt hG U w) f₁ c)ᴴ) +
        Complex.I • (A.localMean Sb r (pt hG U w) f₂ c + (A.localMean Sb r (pt hG U w) f₂ c)ᴴ) := by module
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add k1 ?_)
  rw [norm_smul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  linarith only [k2]

end ActStep

end WalkFamilies

namespace WilsonLoop

open ConjAlgebra GaugeGroup.LieSpace

section Outer

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {n j : ℕ} [NeZero n] {i : Fin j} {F : ScaleForms N n} {e : Fin 4 × Site n} {x : RepArgs N n j}
  {β : Type*} {g ϑ : ℝ} {Sc Tc : Set β} {b : β}

omit [NeZero n] in
/-- The map `ψ_b(X; h)` is within `5g⁻¹‖h‖` of `X`. -/
theorem norm_complexChange_sub_le (hg : 0 < g) {X : GaugeGroup.LieSpace hG} (hX : g * ‖GaugeGroup.LieSpace.val X‖ < 1 / 64) {h : Matrix (Fin N) (Fin N) ℂ} (hh : ‖h‖ ≤ 1 / 32) :
    ‖complexChange g ϑ Sc Tc b X h - GaugeGroup.LieSpace.val X‖ ≤ 5 * (g⁻¹ * ‖h‖) := by
  have h0 : 0 ≤ g⁻¹ * ‖h‖ := mul_nonneg (inv_nonneg.2 hg.le) (norm_nonneg _)
  unfold complexChange
  split_ifs
  · have h1 := norm_smul_val_lt hg hX
    have h2 := norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tc) (b := b) (X := X) (h := h)
    have h3 := norm_psi_sub_sub_le (h1.le.trans (by norm_num)) (h2.trans hh)
    obtain ⟨u, hu⟩ : ∃ u, u = g • GaugeGroup.LieSpace.val X := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = -(boundaryWeight g ϑ Tc b X • h) := ⟨_, rfl⟩
    rw [← hu, ← hw] at h3
    rw [← hu] at h1
    rw [← hw] at h2
    rw [← hu, ← hw]
    have h4 : ‖w‖ * ‖u‖ ≤ ‖h‖ * (1 / 64) := mul_le_mul h2 h1.le (norm_nonneg _) (norm_nonneg _)
    have e1 : g⁻¹ • CoreLean.psi u w - GaugeGroup.LieSpace.val X = g⁻¹ • ((CoreLean.psi u w - u - w) + w) := by
      rw [sub_add_cancel, smul_sub, hu, smul_smul, inv_mul_cancel₀ hg.ne', one_smul]
    rw [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg.le)]
    have h6 := norm_add_le (CoreLean.psi u w - u - w) w
    exact (mul_le_mul_of_nonneg_left (show ‖(CoreLean.psi u w - u - w) + w‖ ≤ 5 * ‖h‖ by linarith only [h2, h3, h4, h6]) (inv_nonneg.2 hg.le)).trans (le_of_eq (by ring))
  · rw [sub_self, norm_zero]
    linarith only [h0]

/-- **The part in `i𝔤` of the outer field** `σ(r, h)` at a rotation with `‖Ad_r^{±1}‖ ≤ 1 + θ`. -/
theorem RepArgs.norm_outerAt_sub_conjTranspose_le (hg : 0 < g) (h : x.SmallAt hG g i F e) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : AdBound (x.r e.2) (1 + θ)) :
    ‖x.outerAt hG g ϑ Sc Tc i F b e - (x.outerAt hG g ϑ Sc Tc i F b e)ᴴ‖ ≤ 2 * (6 * θ * ‖F (i + 1) e.1 e.2‖ + 10 * (g⁻¹ * ‖x.field i e‖)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = complexChange g ϑ Sc Tc b (lieOf hG (F (i + 1) e.1 e.2)) (x.field i e) - F (i + 1) e.1 e.2 := ⟨_, rfl⟩
  have h1 : ‖E‖ ≤ 5 * (g⁻¹ * ‖x.field i e‖) := by
    have k := norm_complexChange_sub_le (ϑ := ϑ) (Sc := Sc) (Tc := Tc) (b := b) hg h.X_le h.h_le.le
    rw [val_lieOf hG h.F_mem] at k
    rw [hE]
    exact k
  have e1 : x.outerAt hG g ϑ Sc Tc i F b e = Ad (x.r e.2) (F (i + 1) e.1 e.2) + Ad (x.r e.2) E := by
    rw [← Ad_add, hE, add_sub_cancel]
    rfl
  have e2 : (Ad (x.r e.2) (F (i + 1) e.1 e.2))ᴴ = Ad (conjU (x.r e.2)) (F (i + 1) e.1 e.2) := by
    rw [← Ad_conjU, (GaugeGroup.mem_lie_iff.1 h.F_mem).2]
  have h2 := hr.norm_sub_conj_le hθ hθ1 (F (i + 1) e.1 e.2)
  have h3 : ‖Ad (x.r e.2) E‖ ≤ 10 * (g⁻¹ * ‖x.field i e‖) := by
    refine ((hr E).1).trans ((mul_le_mul (show 1 + θ ≤ 2 by linarith only [hθ1]) h1 (norm_nonneg _) (by norm_num)).trans (le_of_eq (by ring)))
  rw [e1, Matrix.conjTranspose_add, e2]
  have e3 : Ad (x.r e.2) (F (i + 1) e.1 e.2) + Ad (x.r e.2) E - (Ad (conjU (x.r e.2)) (F (i + 1) e.1 e.2) + (Ad (x.r e.2) E)ᴴ) =
      (Ad (x.r e.2) (F (i + 1) e.1 e.2) - Ad (conjU (x.r e.2)) (F (i + 1) e.1 e.2)) + (Ad (x.r e.2) E - (Ad (x.r e.2) E)ᴴ) := by abel
  rw [e3]
  have h4 := norm_add_le (Ad (x.r e.2) (F (i + 1) e.1 e.2) - Ad (conjU (x.r e.2)) (F (i + 1) e.1 e.2)) (Ad (x.r e.2) E - (Ad (x.r e.2) E)ᴴ)
  have h5 := norm_sub_le (Ad (x.r e.2) E) (Ad (x.r e.2) E)ᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at h5
  linarith only [h2, h3, h4, h5]

end Outer

section Args

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies
  WalkFamilies.ActStep

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {rr g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j}
  {f : ScaleForms N (SequenceAverages.N0 (TT))} {x : RepArgs N (SequenceAverages.N0 (TT)) j} {c : LBond (TT)} {φ₁ φ₂ δ θ D R : ℝ}

/-- **The outer variable near the bond `c`, the boundary field, and the rotation** at a representative: the outer variable is at most `φ₁` within the weighted distance `D` of
`c` and at most `φ₂` everywhere, the boundary field at most `δ`, and `‖Ad_r^{±1}‖ ≤ 1 + θ`. -/
structure RepArgs.OuterBounds (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hG : G.LieInput) (g : ℝ) (Bo : Set (Bd S n)) (i : Fin j)
    (f : ScaleForms N (SequenceAverages.N0 (TT))) (x : RepArgs N (SequenceAverages.N0 (TT)) j) (φ₁ φ₂ δ θ D : ℝ) (c : LBond (TT)) : Prop where
  φ₁_nonneg : 0 ≤ φ₁
  φ₂_nonneg : 0 ≤ φ₂
  δ_nonneg : 0 ≤ δ
  θ_nonneg : 0 ≤ θ
  θ_le : θ ≤ 1
  small : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b)
  rotation : ∀ b ∈ Bo, AdBound (x.r (fineRec hmw hC b).2) (1 + θ)
  near : ∀ b ∈ Bo, ∀ c' : LBond (TT), key S n b = c'.1 → (TT).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < D → ‖f (i + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ ≤ φ₁
  far : ∀ b ∈ Bo, ‖f (i + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ ≤ φ₂
  field : ∀ b ∈ Bo, ‖x.field i (fineRec hmw hC b)‖ ≤ δ

variable (hg : 0 < g) (h : x.OuterBounds hmw hC hG g Bo i f φ₁ φ₂ δ θ D c)
include hg h

/-- The two bounds of the outer field on the bonds of the layers. -/
theorem RepArgs.OuterBounds.outer_le : (∀ c', (TT).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < D → ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c'‖ ≤ (1 + θ) * (φ₁ + 5 * (g⁻¹ * δ))) ∧
    (∀ c', ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c'‖ ≤ (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ))) ∧
      ∀ c', ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c' - (A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c')ᴴ‖ ≤ 2 * (6 * θ * φ₂ + 10 * (g⁻¹ * δ)) := by
  have hg' := inv_nonneg.2 hg.le
  have h0 : 0 ≤ 1 + θ := by linarith only [h.θ_nonneg]
  have hδ := mul_nonneg hg' h.δ_nonneg
  have hφ₁ := h.φ₁_nonneg
  have hφ₂ := h.φ₂_nonneg
  have hθφ := mul_nonneg h.θ_nonneg hφ₂
  have hb : ∀ b ∈ Bo, ‖x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b)‖ ≤ (1 + θ) * (‖f (i + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ + 5 * (g⁻¹ * δ)) := fun b hb =>
    (RepArgs.norm_outerAt_le hg (h.small b hb) h0 (h.rotation b hb)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.field b hb) hg') (by norm_num)) _) h0)
  refine ⟨fun c' hd => ?_, fun c' => ?_, fun c' => ?_⟩
  · rcases lif_cases (N := N) A c' with ⟨b, hk, h1⟩ | h1
    · rw [h1]
      change ‖if b ∈ Bo then x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) else 0‖ ≤ _
      split_ifs with hbo
      · exact (hb b hbo).trans (mul_le_mul_of_nonneg_left (add_le_add_left (h.near b hbo c' hk hd) _) h0)
      · rw [norm_zero]; positivity
    · rw [h1, norm_zero]; positivity
  · rcases lif_cases (N := N) A c' with ⟨b, hk, h1⟩ | h1
    · rw [h1]
      change ‖if b ∈ Bo then x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) else 0‖ ≤ _
      split_ifs with hbo
      · exact (hb b hbo).trans (mul_le_mul_of_nonneg_left (add_le_add_left (h.far b hbo) _) h0)
      · rw [norm_zero]; positivity
    · rw [h1, norm_zero]; positivity
  · have h2 : 0 ≤ 2 * (6 * θ * φ₂ + 10 * (g⁻¹ * δ)) := by linarith only [hδ, hθφ]
    rcases lif_cases (N := N) A c' with ⟨b, hk, h1⟩ | h1
    · rw [h1]
      change ‖(if b ∈ Bo then x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) else 0) - (if b ∈ Bo then x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) else 0)ᴴ‖ ≤ _
      split_ifs with hbo
      · refine (RepArgs.norm_outerAt_sub_conjTranspose_le hg (h.small b hbo) h.θ_nonneg h.θ_le (h.rotation b hbo)).trans ?_
        have k1 := mul_le_mul_of_nonneg_left (h.far b hbo) h.θ_nonneg
        have k2 := mul_le_mul_of_nonneg_left (h.field b hbo) hg'
        linarith only [k1, k2]
      · rw [Matrix.conjTranspose_zero, sub_zero, norm_zero]; exact h2
    · rw [h1, Matrix.conjTranspose_zero, sub_zero, norm_zero]; exact h2

/-- **The bounds of the mean at the arguments** (`prop:inner-pairs`(i), the hypothesis on `Im ã`): the mean at the outer field `σ(r, h)`, and its part in `i𝔤`, if the
quadruples `q_s`, `|s| < R`, of the arguments are admissible on `X_r(b)`. -/
theorem RepArgs.OuterBounds.mean_le (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hb : x.IsBase G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) (hR : 1 < R)
    (hadm : ∀ s : ℂ, ‖s‖ < R → WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet rr F.RW (WalkFamilies.cm c))
      (WalkFamilies.pt hG x.U (mixW hG s (x.quadCoord hG)))) :
    ‖A.localMean Sb rr (WalkFamilies.pt hG x.U (x.quadCoord hG)) (A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c‖ ≤
        F.meanBd (TT) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ)) + Real.exp (-(F.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ)))) ∧
      ‖A.localMean Sb rr (WalkFamilies.pt hG x.U (x.quadCoord hG)) (A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c -
          (A.localMean Sb rr (WalkFamilies.pt hG x.U (x.quadCoord hG)) (A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c)ᴴ‖ ≤
        2 * (F.meanBd (TT) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ)) + Real.exp (-(F.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ)))) / R) +
          2 * (F.meanBd (TT) CD * ((6 * θ * φ₂ + 10 * (g⁻¹ * δ)) + Real.exp (-(F.δI / 8 * D)) * (6 * θ * φ₂ + 10 * (g⁻¹ * δ)))) := by
  obtain ⟨h1, h2, h3⟩ := h.outer_le (Sc := Sc) (Tc := Tc) (ϑ := ϑ) A hg
  have hθ := h.θ_nonneg
  have hφ₁ := h.φ₁_nonneg
  have hφ₂ := h.φ₂_nonneg
  have hδ := mul_nonneg (inv_nonneg.2 hg.le) h.δ_nonneg
  have t₁ : 0 ≤ (1 + θ) * (φ₁ + 5 * (g⁻¹ * δ)) := by positivity
  have t₂ : 0 ≤ (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ)) := by positivity
  have hadm₁ := hadm 1 (by rwa [norm_one])
  rw [mixW_one] at hadm₁
  refine ⟨A.norm_localMean_le hγr hSb t₁ t₂ (fun c' _ hd => h1 c' hd) (fun c' _ => h2 c') hadm₁,
    A.norm_localMean_im_le hγr hSb hb.U_mem _ hR hadm (fun c' => ?_) t₁ t₂ (by positivity) h1 h2 h3⟩
  rcases lif_cases (N := N) A c' with ⟨b, -, h4⟩ | h4
  · rw [h4]
    change (if b ∈ Bo then x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) else 0) ∈ G.lieC
    split_ifs with hbo
    · exact RepArgs.outerAt_mem hg (h.small b hbo) (hb.r_mem _) (hh i _ _)
    · exact (G.lieCSubmodule hG).zero_mem
  · rw [h4]
    exact (G.lieCSubmodule hG).zero_mem

end Args

end WilsonLoop

end CoreLean

end
