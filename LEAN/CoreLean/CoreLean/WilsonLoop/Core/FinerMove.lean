module

public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.GaugeNumbers
public import CoreLean.DT4c
public import CoreLean.LAIVDirect
public import CoreLean.LAIIFC4

/-!
# A term of a finer scale along the move of a step

`cor:finer-derivative`, `prop:finer-moves` at a background, and `prop:r-constituents` (Core, `BALABAN_CORE.tex`), for a term
`f` at scale `j` and fields whose numbers are bounded at a coarser scale `n`.

* `Quint.Num.scale`: the numbers at scale `n` give those at scale `j`, with the powers of `L^{-(n-j)}`.
* `TrivTerm.family_scale_le`: the first bound of `eq:finer-derivative`.
* `movePair`: the pair of `e^{ia₀𝐀}U` with its current; `TrivTerm.movePair_le`: the bound at such pairs.
* `TrivTerm.deriv_cutoff_le`: `eq:r-constituents`.
-/

@[expose] public section

open Set Filter NormedSpace
open scoped Matrix.Norms.L2Operator NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete
  LatticePaths GaugeGroup RelativeAverage

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {X : Set (Tor (ellT S.L S.mT))} {j n : ℕ}
  {β : ℝ} {x₀ : Site (SequenceAverages.N0 S)} {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ} {δ : ℝ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### The change of the scale -/

omit [NeZero N] in
theorem HolderF.scale (hjn : j ≤ n) (hβ0 : 0 ≤ β) {O : Finset (Fin 4 → ℤ)} {hO : O.Nonempty}
    {f : Site (SequenceAverages.N0 S) → Mat} {t : ℝ} (ht : 0 ≤ t) (h : HolderF S X n β O hO f (t / sp S.L S.k n ^ 2)) :
    HolderF S X j β O hO f (t / ((S.L : ℝ) ^ (n - j)) ^ 2 / sp S.L S.k j ^ 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := zero_lt_one.trans_le hL1
  intro x x' hb hne hd
  have h1 := h x x' hb hne (hd.trans (Nat.pow_le_pow_right S.Lpos hjn))
  have e : sp S.L S.k n = sp S.L S.k j * (S.L : ℝ) ^ (n - j) := by
    simp only [sp]; rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hjn]
  have e2 : t / sp S.L S.k n ^ 2 = t / ((S.L : ℝ) ^ (n - j)) ^ 2 / sp S.L S.k j ^ 2 := by
    rw [e, mul_pow, mul_comm, div_div]
  rw [e2] at h1
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hβ0) (by positivity))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_right₀ hL1 hjn)

omit [NeZero N] in
/-- **The numbers at the scale `n` in the units of the scale `j`.** -/
theorem Quint.Num.scale {Q : Quint N (SequenceAverages.N0 S)} (hjn : j ≤ n) (hβ0 : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t)
    (hQ : Q.Num X n β t t) : Q.Num X j β (t / (S.L : ℝ) ^ (n - j)) (t / ((S.L : ℝ) ^ (n - j)) ^ 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hl1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n - j) := one_le_pow₀ hL1
  have hl0 : (0 : ℝ) < (S.L : ℝ) ^ (n - j) := zero_lt_one.trans_le hl1
  have e : sp S.L S.k n = sp S.L S.k j * (S.L : ℝ) ^ (n - j) := by
    simp only [sp]; rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hjn]
  have k1 : ∀ {r : ℝ}, sp S.L S.k n * r ≤ t → sp S.L S.k j * r ≤ t / (S.L : ℝ) ^ (n - j) := fun {r} h => by
    rw [le_div_iff₀ hl0]; rw [e] at h; linarith only [h]
  have k2 : ∀ {r : ℝ}, sp S.L S.k n ^ 2 * r ≤ t → sp S.L S.k j ^ 2 * r ≤ t / ((S.L : ℝ) ^ (n - j)) ^ 2 := fun {r} h => by
    rw [le_div_iff₀ (by positivity)]; rw [e, mul_pow] at h; linarith only [h]
  refine ⟨fun ν x hx => k1 (hQ.A_sup ν x hx), fun μ ν x hx => k2 (hQ.A_grad μ ν x hx), fun μ ν =>
    (hQ.A_holder μ ν).scale hjn hβ0 ht, fun ν x hx => k1 (hQ.B_sup ν x hx), fun μ ν x hx => k2 (hQ.B_grad μ ν x hx),
    ⟨fun μ ν x hμν hx => k2 (hQ.K.sup μ ν x hμν hx), fun μ ν hμν => (hQ.K.holder μ ν hμν).scale hjn hβ0 ht⟩,
    ⟨fun x hx => k2 (hQ.ψ.sup x hx), hQ.ψ.holder.scale hjn hβ0 ht⟩, fun μ x hx => ?_⟩
  have h := hQ.p μ x hx
  rw [e, mul_pow] at h
  have h1 : sp S.L S.k j ^ 3 * ‖Q.p μ x‖ ≤ t / ((S.L : ℝ) ^ (n - j)) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; linarith only [h]
  exact h1.trans (div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ hl1 (by norm_num)))

/-! ### The bound for a family of pairs -/

/-- The weights are at most `Λ` with the constants of the numbers of `P₁`; with the radii of the core
`Λ = C_FL⁶C_J/ρ_{2,j}`. -/
structure QWeights.Le (w : QWeights) (N : ℕ) (Λ : ℝ) : Prop where
  pos : 0 < Λ
  h₁ : 2 ^ 14 * (w.w₁ : ℝ) ≤ Λ
  h₂ : 2 ^ 17 * (w.w₂ : ℝ) ≤ Λ
  h₃ : 2 ^ 30 * Real.sqrt N * (w.w₃ : ℝ) ≤ Λ
  h₄ : 3 * (w.w₄ : ℝ) ≤ Λ

/-- **The condition `eq:finer-derivative-condition`** on the number `t` and the scales. -/
structure FinerCond (S : SeqDom) (j n : ℕ) (δ Λ t : ℝ) : Prop where
  pos : 0 < t
  le_one : t ≤ 1
  c₁ : δ * (t / (S.L : ℝ) ^ (n - j)) ≤ 1 / 4096
  c₂ : 2 * Λ * δ * (t / ((S.L : ℝ) ^ (n - j)) ^ 2) ≤ 1 / 4

omit [NeZero N] in
theorem TrivTerm.bound_nonneg {w₀ : QWeights} {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG X j β w₀ 𝔇 f ϱ) : 0 ≤ ϱ :=
  (norm_nonneg _).trans (hf.bound 0 (by rw [map_zero]; exact one_pos))

/-- **`cor:finer-derivative`**, the first bound, for a family of pairs: if the numbers of the quintuples are at most `t` at
the scale `n`, then `|f(q(w)) - f(1, 0)| ≤ 32ϱ(Λδ_Zt)²L^{-4(n-j)}`. -/
theorem TrivTerm.family_scale_le (hsimple : G.IsSimple) (hjn : j ≤ n) (hn : n ≤ S.k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {w₀ : QWeights} {Λ : ℝ} (hw₀ : w₀.Le N Λ)
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG X j β w₀ 𝔇 f ϱ) (hg : BoxGeom S X j δ x₀ crd) {t : ℝ} (ht : FinerCond S j n δ Λ t)
    {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hst : ∀ w ∈ Ω, star w ∈ Ω)
    {Q : (ι → ℂ) → Quint N (SequenceAverages.N0 S)} (hQa : ∀ w ∈ Ω, AnQuint Q w) (hQl : ∀ w ∈ Ω, (Q w).InLie G)
    (hQn : ∀ w ∈ Ω, (Q w).Num X n β t t)
    (hQr : ∀ w ∈ Ω, star w = w → ∀ ν, (Q w).A ν x₀ ∈ G.lie ∧ (Q w).B ν x₀ ∈ G.lie)
    {q : (ι → ℂ) → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hqa : AnalyticOnNhd ℂ (fun w => f (q w)) Ω) (hqr : ∀ w ∈ Ω, star w = w → q w ∈ 𝔇 ∧ IsRealPair G (q w))
    {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : ∀ x, v x ∈ G.carrier)
    (hq1 : ∀ w ∈ Ω, star w = w → ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (Q w).cfg (aC S) μ x = (q w).1.gauge v μ x)
    (hq2 : ∀ w ∈ Ω, star w = w → ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
      (Q w).second (aC S) hG μ x = Ad (v x) ((q w).2 μ x)) {w : ι → ℂ} (hw : w ∈ Ω) :
    ‖f (q w) - f (1, 0)‖ ≤ 32 * ϱ * (Λ * δ * t) ^ 2 / ((S.L : ℝ) ^ (n - j)) ^ 4 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  set l : ℝ := (S.L : ℝ) ^ (n - j) with hl
  have hl1 : (1 : ℝ) ≤ l := one_le_pow₀ hL1
  have hl0 : (0 : ℝ) < l := zero_lt_one.trans_le hl1
  have ht0 := ht.pos
  have hδ0 : 0 < δ := zero_lt_one.trans_le hg.one_le
  have hΛ := hw₀.pos
  have hs : SmallNum δ (t / l) (t / l ^ 2) := by
    refine ⟨by positivity, div_le_div_of_nonneg_left ht0.le hl0 ?_, ht.c₁⟩
    rw [sq]; exact le_mul_of_one_le_left hl0.le hl1
  set M := δ * (t / l ^ 2 + (t / l) ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have hMle : M ≤ δ * (2 * (t / l ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hδ0.le
    have h1 : (t / l) ^ 2 ≤ t / l ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_left ht0.le ht.le_one) (by positivity)
    linarith only [h1]
  set σ := 2 * Λ * δ * (t / l ^ 2) with hσ
  have hΛM : Λ * M ≤ σ := (mul_le_mul_of_nonneg_left hMle hΛ.le).trans_eq (by rw [hσ]; ring)
  have hsm : w₀.Small N M σ := by
    refine ⟨by positivity, ht.c₂, ?_, ?_, ?_, ?_⟩
    · exact le_trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hw₀.h₁ hM0)) hΛM
    · exact le_trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hw₀.h₂ hM0)) hΛM
    · exact le_trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hw₀.h₃ hM0)) hΛM
    · exact le_trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hw₀.h₄ hM0)) hΛM
  have h := hf.family_norm_sub_le hsimple (hjn.trans hn) hβ0 hβ1 hg hs hsm ho hc hst hQa hQl
    (fun w hw => (hQn w hw).scale hjn hβ0 ht0.le) hQr hqa hqr hv hq1 hq2 hw
  refine h.trans_eq ?_
  rw [hσ]; field_simp; ring

/-! ### The moved background -/

/-- **The pair of `e^{ia₀𝐀}U` with its current.** -/
def movePair (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (𝒜 : Form1 N (SequenceAverages.N0 S)) :
    Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) :=
  (expMul (aC S) 𝒜 U, current (aC S) hG (expMul (aC S) 𝒜 U))

omit [NeZero N] in
lemma flat2_zero {h : ℝ} (hh : 0 ≤ h) : Flat2 S X n β h (0 : Form2 N (SequenceAverages.N0 S)) := by
  refine ⟨fun μ ν x _ _ => ?_, fun μ ν _ x x' _ _ _ => ?_⟩
  · show _ * ‖(0 : Mat)‖ ≤ h
    rw [norm_zero, mul_zero]; exact hh
  · show ‖(0 : Mat) - 0‖ ≤ _
    rw [sub_zero, norm_zero]
    exact mul_nonneg (div_nonneg hh (sq_nonneg _)) (Real.rpow_nonneg (by positivity) _)

omit [NeZero N] in
lemma flat0_zero {h : ℝ} (hh : 0 ≤ h) : Flat0 S X n β h (0 : Form0 N (SequenceAverages.N0 S)) := by
  refine ⟨fun x _ => ?_, fun x x' _ _ _ => ?_⟩
  · show _ * ‖(0 : Mat)‖ ≤ h
    rw [norm_zero, mul_zero]; exact hh
  · show ‖(0 : Mat) - 0‖ ≤ _
    rw [sub_zero, norm_zero]
    exact mul_nonneg (div_nonneg hh (sq_nonneg _)) (Real.rpow_nonneg (by positivity) _)

/-- **`prop:finer-moves` at a background `U` with its current**: for a family `𝐀(w)` of fields whose three numbers at the
scale `n` with the gauge field `U` are at most `t_*`. -/
theorem TrivTerm.movePair_le (hsimple : G.IsSimple) (hjn : j ≤ n) (hn : n ≤ S.k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {w₀ : QWeights} {Λ : ℝ} (hw₀ : w₀.Le N Λ)
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG X j β w₀ 𝔇 f ϱ) (hg : BoxGeom S X j δ x₀ crd)
    {tA : ℝ} {U : Config N (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Form1 N (SequenceAverages.N0 S)} (hU : GaugeOn G S X n tA U v A) {tJ : ℝ}
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k n ^ 3 * ‖current (aC S) hG U μ x‖ ≤ tJ)
    {ts t : ℝ} (hAt : tA ≤ t) (hJt : tJ ≤ t) (hst' : 2 * ts ≤ t) (ht : FinerCond S j n δ Λ t)
    {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hst : ∀ w ∈ Ω, star w ∈ Ω)
    {𝒜 : (ι → ℂ) → Form1 N (SequenceAverages.N0 S)} (h𝒜 : ∀ w ∈ Ω, ∀ ν x, AnalyticAt ℂ (fun w => 𝒜 w ν x) w)
    (h𝒜l : ∀ w ∈ Ω, ∀ ν x, 𝒜 w ν x ∈ G.lieC) (h𝒜r : ∀ w ∈ Ω, star w = w → ∀ ν x, 𝒜 w ν x ∈ G.lie)
    (h𝒜b : ∀ w ∈ Ω, FieldBounds S X n U β ts (𝒜 w))
    (hqa : AnalyticOnNhd ℂ (fun w => f (movePair hG U (𝒜 w))) Ω)
    (hq𝔇 : ∀ w ∈ Ω, star w = w → movePair hG U (𝒜 w) ∈ 𝔇) {w : ι → ℂ} (hw : w ∈ Ω) :
    ‖f (movePair hG U (𝒜 w)) - f (1, 0)‖ ≤ 32 * ϱ * (Λ * δ * t) ^ 2 / ((S.L : ℝ) ^ (n - j)) ^ 4 := by
  have ht0 := ht.pos
  have hv := hU.hv
  -- the configuration `e^{ia₀A}` is `U^v` on the bonds of `X`
  have eB : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, expMul (aC S) A 1 ν x = U.gauge v ν x := fun ν x hx => by
    rw [hU.eq ν x hx]; exact expMul_one_apply _ _ _
  have hAl : ∀ ν x, A ν x ∈ G.lieC := fun ν x => GaugeGroup.lie_subset_lieC (hU.hA ν x)
  have h1l : ∀ μ x, (1 : Config N (SequenceAverages.N0 S)) μ x ∈ G.complexified := fun _ _ => G.complexified.one_mem
  set p₀ : Form1 N (SequenceAverages.N0 S) := current (aC S) hG (expMul (aC S) A 1) with hp₀
  set Q : (ι → ℂ) → Quint N (SequenceAverages.N0 S) := fun w => ⟨AdF1 v (𝒜 w), A, 0, 0, p₀⟩ with hQ
  -- the pair of the quintuple
  have ecfg : ∀ w, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ,
      (Q w).cfg (aC S) μ x = (movePair hG U (𝒜 w)).1.gauge v μ x := fun w μ x hx => by
    have h1 : (movePair hG U (𝒜 w)).1.gauge v = expMul (aC S) (AdF1 v (𝒜 w)) (U.gauge v) :=
      (DirectAction.expMul_gauge' (aC S) U (𝒜 w) v).symm
    rw [h1]
    show expU _ * expMul (aC S) A 1 μ x = expU _ * U.gauge v μ x
    rw [eB μ x hx]
  have esec : ∀ w μ x, IsInteriorBond S (fineSet S X) μ x →
      (Q w).second (aC S) hG μ x = Ad (v x) ((movePair hG U (𝒜 w)).2 μ x) := fun w μ x hx => by
    have e1 : Ds2 (aC S) (1 : Config N (SequenceAverages.N0 S)) (0 : Form2 N (SequenceAverages.N0 S)) μ x = 0 := by
      simp [Ds2, Dbw, Ad]
    have e2 : D0 (aC S) (expMul (aC S) A 1) (0 : Form0 N (SequenceAverages.N0 S)) μ x = 0 := by simp [D0, Dfw, Ad]
    have e3 : current (aC S) hG ((Q w).cfg (aC S)) μ x = Ad (v x) ((movePair hG U (𝒜 w)).2 μ x) := by
      rw [current_congr_interior hG (ecfg w) hx, current_gauge_of_mem_carrier (aC S) hG _ hv]
      rfl
    show p₀ μ x + Ds2 (aC S) 1 0 μ x + current (aC S) hG ((Q w).cfg (aC S)) μ x - p₀ μ x +
      D0 (aC S) (expMul (aC S) A 1) 0 μ x = _
    rw [e1, e2, e3]; abel
  refine hf.family_scale_le hsimple hjn hn hβ0 hβ1 hw₀ hg ht ho hc hst (Q := Q)
    (q := fun w => movePair hG U (𝒜 w)) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw hwr ν => ?_) hqa
    (fun w hw hwr => ⟨hq𝔇 w hw hwr, ?_⟩) hv (fun w _ _ => ecfg w) (fun w _ _ => esec w) hw
  · exact ⟨fun ν x => SFBounds.Ad_analyticAt analyticAt_const (h𝒜 w hw ν x), fun _ _ => analyticAt_const,
      fun _ _ _ => analyticAt_const, fun _ => analyticAt_const, fun _ _ => analyticAt_const⟩
  · have h0 : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
    exact ⟨fun ν x => GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hv x)) (h𝒜l w hw ν x), hAl,
      fun _ _ _ => h0, fun _ => h0, fun μ x => current_mem_lieC _ hG (expMul_mem _ hG h1l hAl) μ x,
      fun _ _ _ => neg_zero.symm⟩
  · have h1 := (hU.flat1 hn hβ1 (h𝒜b w hw)).mono hst'
    refine ⟨h1.sup, h1.grad, h1.holder, fun ν x hx => (hU.sup ν x hx).trans hAt, fun μ ν x hx =>
      (hU.grad μ ν x hx).trans hAt, flat2_zero ht0.le, flat0_zero ht0.le, fun μ x hx => ?_⟩
    show sp S.L S.k n ^ 3 * ‖p₀ μ x‖ ≤ t
    have e : p₀ μ x = Ad (v x) (current (aC S) hG U μ x) := by
      rw [hp₀, current_congr_interior hG eB hx, current_gauge_of_mem_carrier (aC S) hG _ hv]
      rfl
    rw [e, SmallPlaquettes.norm_Ad_unitary G (hv x)]
    exact (hJ μ x hx).trans hJt
  · exact ⟨G.Ad_mem_lie (hv x₀) (h𝒜r w hw hwr ν x₀), hU.hA ν x₀⟩
  · have h1 := expMul_mem_carrier (a0 S) (h𝒜r w hw hwr) hU.hU
    exact ⟨h1, current_mem_lie hG (a0 S) h1⟩

/-! ### The derivative along a cut-off field -/

omit [NeZero N] in
/-- **Cauchy's estimate on an open disc.** -/
theorem norm_deriv_le_of_disc {F : ℂ → ℂ} {r C : ℝ} (hr : 0 < r) (hF : ∀ z, ‖z‖ < r → AnalyticAt ℂ F z)
    (hb : ∀ z, ‖z‖ < r → ‖F z‖ ≤ C) : ‖deriv F 0‖ ≤ C / r := by
  rw [le_div_iff₀ hr]
  by_contra hcon
  push Not at hcon
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 (by rwa [norm_zero]))
  have hD : 0 < ‖deriv F 0‖ := by
    rcases (norm_nonneg (deriv F 0)).eq_or_lt with h | h
    · rw [← h, zero_mul] at hcon; exact absurd hC (not_le.2 hcon)
    · exact h
  obtain ⟨r', h1, h2⟩ := exists_between ((div_lt_iff₀' hD).2 hcon)
  have hr' : 0 < r' := (div_nonneg hC hD.le).trans_lt h1
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (f := F) hr'
    (DifferentiableOn.diffContOnCl fun z hz => by
      rw [closure_ball _ hr'.ne', mem_closedBall_zero_iff] at hz
      exact (hF z (hz.trans_lt h2)).differentiableAt.differentiableWithinAt)
    (fun z hz => hb z ((mem_sphere_zero_iff_norm.1 hz).trans_lt h2))
  rw [le_div_iff₀ hr'] at h3
  rw [div_lt_iff₀' hD] at h1
  exact absurd h3 (not_le.2 h1)

/-- The parameters `(s, t, τ)`. -/
def par3 {ι : Type*} (s : ι → ℂ) (t τ : ℂ) : ι ⊕ Fin 2 → ℂ := Sum.elim s ![t, τ]

/-- **The field `(t + τζ)𝓗(s)`** at the parameters `(s, t, τ)`. -/
def cutField {ι : Type*} (ζ : Site (SequenceAverages.N0 S) → ℝ) (H : (ι → ℂ) → Form1 N (SequenceAverages.N0 S))
    (w : ι ⊕ Fin 2 → ℂ) : Form1 N (SequenceAverages.N0 S) :=
  w (Sum.inr 0) • H (fun i => w (Sum.inl i)) + w (Sum.inr 1) • zetaField S ζ (H fun i => w (Sum.inl i))

/-- The parameters at which the numbers of `(t + τζ)𝓗(s)` are less than `t_*`. -/
def cutSet {ι : Type*} (Ω : Set (ι → ℂ)) (h c ts : ℝ) : Set (ι ⊕ Fin 2 → ℂ) :=
  {w | (fun i => w (Sum.inl i)) ∈ Ω ∧ ‖w (Sum.inr 0)‖ * h + ‖w (Sum.inr 1)‖ * ((1 + 3 * c) * h) < ts}

section CutSet

variable {ι : Type*} {Ω : Set (ι → ℂ)} {h c ts : ℝ}

theorem isOpen_cutSet [Fintype ι] (ho : IsOpen Ω) : IsOpen (cutSet Ω h c ts) := by
  have h1 : Continuous fun (w : ι ⊕ Fin 2 → ℂ) (i : ι) => w (Sum.inl i) := by fun_prop
  have h2 : Continuous fun w : ι ⊕ Fin 2 → ℂ => ‖w (Sum.inr 0)‖ * h + ‖w (Sum.inr 1)‖ * ((1 + 3 * c) * h) := by fun_prop
  exact (ho.preimage h1).inter (isOpen_lt h2 continuous_const)

theorem convex_cutSet (hc : Convex ℝ Ω) (hh : 0 ≤ h) (hc0 : 0 ≤ c) : Convex ℝ (cutSet Ω h c ts) := by
  rintro w ⟨h1, h2⟩ w' ⟨h1', h2'⟩ a b ha hb hab
  refine ⟨hc h1 h1' ha hb hab, ?_⟩
  have n1 : ∀ i, ‖(a • w + b • w') i‖ ≤ a * ‖w i‖ + b * ‖w' i‖ := fun i => by
    refine (norm_add_le (a • w i) (b • w' i)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hk : 0 ≤ (1 + 3 * c) * h := by positivity
  have m1 := mul_le_mul_of_nonneg_right (n1 (Sum.inr 0)) hh
  have m2 := mul_le_mul_of_nonneg_right (n1 (Sum.inr 1)) hk
  refine lt_of_le_of_lt (add_le_add m1 m2) ?_
  have e : (a * ‖w (Sum.inr 0)‖ + b * ‖w' (Sum.inr 0)‖) * h + (a * ‖w (Sum.inr 1)‖ + b * ‖w' (Sum.inr 1)‖) *
      ((1 + 3 * c) * h) = a * (‖w (Sum.inr 0)‖ * h + ‖w (Sum.inr 1)‖ * ((1 + 3 * c) * h)) +
        b * (‖w' (Sum.inr 0)‖ * h + ‖w' (Sum.inr 1)‖ * ((1 + 3 * c) * h)) := by ring
  have e2 : ts = a * ts + b * ts := by rw [← add_mul, hab, one_mul]
  rw [e, e2]
  rcases ha.eq_or_lt with h0 | h0
  · have hb1 : b = 1 := by linarith only [hab, h0]
    rw [← h0, hb1, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul]; exact h2'
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h2 h0) (mul_le_mul_of_nonneg_left h2'.le hb)

theorem star_mem_cutSet (hst : ∀ w ∈ Ω, star w ∈ Ω) {w : ι ⊕ Fin 2 → ℂ} (hw : w ∈ cutSet Ω h c ts) :
    star w ∈ cutSet Ω h c ts := by
  refine ⟨hst _ hw.1, ?_⟩
  show ‖star (w (Sum.inr 0))‖ * h + ‖star (w (Sum.inr 1))‖ * _ < ts
  rw [norm_star, norm_star]; exact hw.2

theorem par3_mem {s : ι → ℂ} (hs : s ∈ Ω) (hh : 0 < h) (hc0 : 0 ≤ c) {t τ : ℂ} (ht : ‖t‖ ≤ 1)
    (hτ : ‖τ‖ < (ts - h) / ((1 + 3 * c) * h)) : par3 s t τ ∈ cutSet Ω h c ts := by
  refine ⟨hs, ?_⟩
  show ‖t‖ * h + ‖τ‖ * ((1 + 3 * c) * h) < ts
  rw [lt_div_iff₀ (by positivity)] at hτ
  have h1 := mul_le_mul_of_nonneg_right ht hh.le
  linarith only [h1, hτ]

end CutSet

/-- **`prop:r-constituents`.** Let `𝓗(s)`, `s ∈ Ω`, be a family of fields with the numbers `h` at the scale `n` with the
gauge field `U`, and `ζ` a function with the bounds `c_ζ`. With `r = (t_* - h)/((1 + 3c_ζ)h)` the derivative `D(t)` at
`τ = 0` of the value of `f` at the pair of `e^{ia₀(t + τζ)𝓗(s)}U` with its current is, for `|t| ≤ 1`, at most `ϱ/r`, and at
most `(32ϱ/r)(Λδ_ZT)²L^{-4(n-j)}` if `T` satisfies the condition of `cor:finer-derivative`. -/
theorem TrivTerm.deriv_cutoff_le (hβ1 : β ≤ 1) {w₀ : QWeights} {Λ : ℝ}
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG X j β w₀ 𝔇 f ϱ) (hjn : j ≤ n) (hn : n ≤ S.k)
    {tA : ℝ} {U : Config N (SequenceAverages.N0 S)} {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Form1 N (SequenceAverages.N0 S)} (hU : GaugeOn G S X n tA U v A)
    {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hst : ∀ w ∈ Ω, star w ∈ Ω)
    {H : (ι → ℂ) → Form1 N (SequenceAverages.N0 S)} (hH : ∀ s ∈ Ω, ∀ ν x, AnalyticAt ℂ (fun s => H s ν x) s)
    (hHl : ∀ s ∈ Ω, ∀ ν x, H s ν x ∈ G.lieC) (hHr : ∀ s ∈ Ω, star s = s → ∀ ν x, H s ν x ∈ G.lie)
    {h c ts : ℝ} (hh : 0 < h) (hc0 : 0 ≤ c) (hts : h < ts) (hHb : ∀ s ∈ Ω, FieldBounds S X n U β h (H s))
    {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : ZetaBounds S X n c ζ)
    (hqa : AnalyticOnNhd ℂ (fun w => f (movePair hG U (cutField ζ H w))) (cutSet Ω h c ts))
    (hqb : ∀ w ∈ cutSet Ω h c ts, ‖f (movePair hG U (cutField ζ H w))‖ ≤ ϱ)
    (hq𝔇 : ∀ w ∈ cutSet Ω h c ts, star w = w → movePair hG U (cutField ζ H w) ∈ 𝔇)
    {s : ι → ℂ} (hs : s ∈ Ω) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖deriv (fun τ => f (movePair hG U (cutField ζ H (par3 s t τ)))) 0‖ ≤ ϱ / ((ts - h) / ((1 + 3 * c) * h)) ∧
      ∀ {tJ T : ℝ}, G.IsSimple → 0 ≤ β → w₀.Le N Λ → BoxGeom S X j δ x₀ crd →
        (∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k n ^ 3 * ‖current (aC S) hG U μ x‖ ≤ tJ) →
          tA ≤ T → tJ ≤ T → 2 * ts ≤ T → FinerCond S j n δ Λ T →
            ‖deriv (fun τ => f (movePair hG U (cutField ζ H (par3 s t τ)))) 0‖ ≤
              32 * ϱ * (Λ * δ * T) ^ 2 / ((S.L : ℝ) ^ (n - j)) ^ 4 / ((ts - h) / ((1 + 3 * c) * h)) := by
  set r := (ts - h) / ((1 + 3 * c) * h) with hr
  have hr0 : 0 < r := div_pos (sub_pos.2 hts) (by positivity)
  have hpar : ∀ τ₀ : ℂ, AnalyticAt ℂ (fun τ => par3 s t τ) τ₀ := fun τ₀ => by
    refine analyticAt_pi_iff.2 fun i => ?_
    match i with
    | Sum.inl i => exact analyticAt_const
    | Sum.inr 0 => exact analyticAt_const
    | Sum.inr 1 => exact analyticAt_id
  have hmem : ∀ τ : ℂ, ‖τ‖ < r → par3 s t τ ∈ cutSet Ω h c ts := fun τ hτ => par3_mem hs hh hc0 ht hτ
  have han : ∀ τ : ℂ, ‖τ‖ < r → AnalyticAt ℂ (fun τ => f (movePair hG U (cutField ζ H (par3 s t τ)))) τ := fun τ hτ =>
    (hqa _ (hmem τ hτ)).comp (hpar τ)
  refine ⟨norm_deriv_le_of_disc hr0 han fun τ hτ => hqb _ (hmem τ hτ), ?_⟩
  intro tJ T hsimple hβ0 hw₀ hg hJ hAT hJT hsT hT
  have hpr : ∀ w₁ : ι ⊕ Fin 2 → ℂ, AnalyticAt ℂ (fun w : ι ⊕ Fin 2 → ℂ => fun i => w (Sum.inl i)) w₁ := fun w₁ =>
    analyticAt_pi_iff.2 fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ⊕ Fin 2 => ℂ) (Sum.inl i)).analyticAt w₁
  have hco : ∀ (i : ι ⊕ Fin 2) (w₁ : ι ⊕ Fin 2 → ℂ), AnalyticAt ℂ (fun w : ι ⊕ Fin 2 → ℂ => w i) w₁ := fun i w₁ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ⊕ Fin 2 => ℂ) i).analyticAt w₁
  have hHc : ∀ w ∈ cutSet Ω h c ts, ∀ ν x, AnalyticAt ℂ (fun w : ι ⊕ Fin 2 → ℂ => H (fun i => w (Sum.inl i)) ν x) w :=
    fun w hw ν x => by
      have key : ∀ F : (ι → ℂ) → Mat, AnalyticAt ℂ F (fun i => w (Sum.inl i)) →
          AnalyticAt ℂ (fun w : ι ⊕ Fin 2 → ℂ => F fun i => w (Sum.inl i)) w := fun F hF =>
        AnalyticAt.comp (f := fun (w : ι ⊕ Fin 2 → ℂ) (i : ι) => w (Sum.inl i)) hF (hpr w)
      exact key _ (hH _ hw.1 ν x)
  have hb : ∀ w ∈ cutSet Ω h c ts, ‖f (movePair hG U (cutField ζ H w)) - f (1, 0)‖ ≤
      32 * ϱ * (Λ * δ * T) ^ 2 / ((S.L : ℝ) ^ (n - j)) ^ 4 := fun w hw =>
    hf.movePair_le hsimple hjn hn hβ0 hβ1 hw₀ hg hU hJ hAT hJT hsT hT (isOpen_cutSet ho) (convex_cutSet hc hh.le hc0)
      (fun w hw => star_mem_cutSet hst hw) (𝒜 := cutField ζ H)
      (fun w hw ν x => ((hco _ w).smul (hHc w hw ν x)).add ((hco _ w).smul (hHc w hw ν x).fun_const_smul))
      (fun w hw ν x => (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hHl _ hw.1 ν x))
        ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem _ (hHl _ hw.1 ν x))))
      (fun w hw hwr ν x => by
        have h1 : ∀ i, w i = ((w i).re : ℂ) := fun i => (Complex.conj_eq_iff_re.1 (congrFun hwr i)).symm
        have h2 := hHr _ hw.1 (funext fun i => congrFun hwr (Sum.inl i)) ν x
        show w (Sum.inr 0) • H _ ν x + w (Sum.inr 1) • (((ζ x : ℝ) : ℂ) • H _ ν x) ∈ G.lie
        rw [h1 (Sum.inr 0), h1 (Sum.inr 1)]
        exact hG.add_mem _ (G.smul_mem_lie h2 _) _ (G.smul_mem_lie (G.smul_mem_lie h2 _) _))
      (fun w hw => ((hHb _ hw.1).smul le_rfl |>.add (((hHb _ hw.1).zeta hn hU.hU hβ1 hc0 hζ).smul le_rfl)).mono_h
        hw.2.le) hqa hq𝔇 hw
  have hd : deriv (fun τ => f (movePair hG U (cutField ζ H (par3 s t τ)))) 0 =
      deriv (fun τ => f (movePair hG U (cutField ζ H (par3 s t τ))) - f (1, 0)) 0 := (deriv_sub_const _).symm
  rw [hd]
  exact norm_deriv_le_of_disc hr0 (fun τ hτ => (han τ hτ).sub analyticAt_const) fun τ hτ => hb _ (hmem τ hτ)

end CoreLean.WilsonLoop

end
