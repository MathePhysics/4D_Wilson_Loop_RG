module

public import CoreLean.WilsonLoop.Core.DerivedTerms
public import CoreLean.LAFieldConfig
public import CoreLean.LADivRestrict
public import CoreLean.FT2
public import CoreLean.LAKGaugeReal

@[expose] public section

/-!
# The derivative of a term of the second family along a move of its argument

Core (`BALABAN_CORE.tex`), `prop:far-terms-pairs`. A step treats a regular term directly through its derivative along a move of the argument, which is
bounded by Cauchy's estimate on a disc of moves. For a family on the pairs of the constructions the moved pairs have to be pairs of the sets of the
family.

* `holder0On_congr_config`, `IsMoveField.congr_config`: the numbers of a field of a move read the gauge field on the bonds of the set only.
* `IsMoveField.line`: the numbers of the fields on a disc of moves.
* `movedPair_eq_move`: the moved pair over the restriction of a pair has the entries of the moved pair, the second one at the interior bonds.
* `gaugePair_movedPair`, `IsMoveField.gauge`: the covariance of the moves under the transformations with values in `G`.
* `TermsOn.norm_deriv_move_le`: Cauchy's estimate, for any class of pairs which contains the moved pairs.
* `far_terms_pairs`: `prop:far-terms-pairs`.
-/

open Set Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-! ### The gauge field on the bonds of the set -/

omit [NeZero N] in
/-- The Hölder number of a function reads the gauge field on the bonds of the set only. -/
theorem holder0On_congr_config {X : Set Torus} {j : ℕ} {U U' : Cfg} {β : ℝ} {ψ : Form0 N (SequenceAverages.N0 S)}
    (hN : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S) (hUU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U μ x = U' μ x) :
    holder0On S X j U β ψ = holder0On S X j U' β ψ := by
  have key : ∀ (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))),
      pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ j → Transports.IsShortest x x' γ → U.hol γ = U'.hol γ := by
    intro x x' γ hP hd hγ
    have hN' : 4 * Blocks.d1 x x' < SequenceAverages.N0 S := by
      have := Nat.mul_le_mul_left 4 hd; omega
    have hpath := shortest_pairBox S siteOffsets_nonempty (by simp [siteOffsets]) hγ hN'
    exact RetainedUnit.hol_congr U U' γ fun b hb => val_congr_of_ends hUU ⟨hP (hpath b hb).1, hP (hpath b hb).2⟩
  have hset : holderTermsOn S.L j U β (fun _ : Unit => ψ) (fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) =
      holderTermsOn S.L j U' β (fun _ : Unit => ψ) (fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) := by
    ext t
    constructor
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [key x x' γ hP hd hγ]⟩
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [key x x' γ hP hd hγ]⟩
  rw [holder0On, holder0On, holderNormOn, holderNormOn, hset]

/-- The conditions on the field of a move read the gauge field on the bonds of the set only. -/
theorem IsMoveField.congr_config {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {X : Set Torus} {U U' : Cfg} {h : ℝ} {A : Forms}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hN : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hUU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U μ x = U' μ x) (hA : IsMoveField Q n X U h A ψ') : IsMoveField Q n X U' h A ψ' :=
  ⟨hA.form_mem, hA.fun_mem, hA.form.congr_config hN hUU, hA.fun_sup, (holder0On_congr_config hN hUU) ▸ hA.fun_holder⟩

/-- **The line of the fields of a move**: if the numbers of `𝐀₀`, `ψ'₀` and of `rδ𝐀`, `rδψ'` are at most `h/3`, those of `𝐀₀ + tδ𝐀`, `ψ'₀ + tδψ'` are at
most `h` for `|t| < 2r`. -/
theorem IsMoveField.line {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {X : Set Torus} {U : Cfg} {h : ℝ} (hh : 0 ≤ h) {A₀ δA : Forms}
    {ψ₀ δψ : Form0 N (SequenceAverages.N0 S)} {r : ℝ} (hr : 0 < r) (hA₀ : IsMoveField Q n X U (h / 3) A₀ ψ₀)
    (hδA : IsMoveField Q n X U (h / 3) (((r : ℝ) : ℂ) • δA) (((r : ℝ) : ℂ) • δψ)) {t : ℂ} (ht : ‖t‖ < 2 * r) :
    IsMoveField Q n X U h (A₀ + t • δA) (ψ₀ + t • δψ) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := shift_domain_line S U Q.βd A₀ δA ψ₀ δψ hr hA₀.form.sup hA₀.form.grad hA₀.form.holder hA₀.fun_sup
    hA₀.fun_holder hδA.form.sup hδA.form.grad hδA.form.holder hδA.fun_sup hδA.fun_holder t
  have hrC : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hδA1 : ∀ μ x, δA μ x ∈ G.lieC := fun μ x => by
    have h1 := (G.lieCSubmodule hG).smul_mem ((r : ℂ)⁻¹) (hδA.form_mem μ x)
    rwa [Pi.smul_apply, Pi.smul_apply, inv_smul_smul₀ hrC] at h1
  have hδψ1 : ∀ x, δψ x ∈ G.lieC := fun x => by
    have h1 := (G.lieCSubmodule hG).smul_mem ((r : ℂ)⁻¹) (hδA.fun_mem x)
    rwa [Pi.smul_apply, inv_smul_smul₀ hrC] at h1
  have h1 : h / 3 + ‖t‖ * (h / 3) / r ≤ h := by
    have h2 : ‖t‖ * (h / 3) / r ≤ 2 * (h / 3) := by
      rw [div_le_iff₀ hr]
      have h3 := mul_le_mul_of_nonneg_right ht.le (by linarith only [hh] : 0 ≤ h / 3)
      linarith only [h3]
    linarith only [h2]
  exact ⟨fun μ x => (G.lieCSubmodule hG).add_mem (hA₀.form_mem μ x) ((G.lieCSubmodule hG).smul_mem t (hδA1 μ x)),
    fun x => (G.lieCSubmodule hG).add_mem (hA₀.fun_mem x) ((G.lieCSubmodule hG).smul_mem t (hδψ1 x)),
    ⟨l1.trans h1, l2.trans h1, l3.trans h1⟩, l4.trans h1, l5.trans h1⟩

omit [NeZero N] in
/-- The restriction of a configuration, read on the lattice, agrees with it on the bonds of the set. -/
theorem supportedConfigValue_restrict_apply (X : Set Torus) (U : Cfg) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : x ∈ bondsOf (fineSet S X) μ) : supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U) μ x = U μ x :=
  configValue_on S _ hx

/-! ### The moved pair over a restriction -/

omit [NeZero N] in
/-- **The moved pair over the restriction of a pair.** Let `q` be a pair on `X` with the first entry of `P`, and with its second entry at the interior
bonds. Then the moved pair over `q` has the first entry of the moved pair over `P`, and its second entry at the interior bonds. -/
theorem movedPair_eq_move (hG : G.LieInput) (P : PairData S N) {X : Set Torus} {q : RetainedSmallField.PairOn (N := N) S X}
    (h1 : q.1 = restrictSupport S (fineSet S X) P.Ub)
    (h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = P.J b.val.1 b.val.2) (j : ℕ) (Ω : ℕ → Set Torus)
    (A : Forms) (ψ' : Form0 N (SequenceAverages.N0 S)) :
    (movedPair S hG q A ψ').1 = restrictSupport S (fineSet S X) (P.move hG j Ω X A ψ').Ub ∧
      ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → (movedPair S hG q A ψ').2 b = (P.move hG j Ω X A ψ').J b.val.1 b.val.2 := by
  have hV : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → pairConfig S q μ x = P.Ub μ x := fun μ x hx => by
    show supportedConfigValue S (fineSet S X) q.1 μ x = _
    rw [h1]
    exact supportedConfigValue_restrict_apply X P.Ub μ x hx
  refine ⟨funext fun b => ?_, fun b hb => ?_⟩
  · show expU (Complex.I • (((a0 S : ℝ) : ℂ) • A b.val.1 b.val.2)) * pairConfig S q b.val.1 b.val.2 =
      expU (Complex.I • (((a0 S : ℝ) : ℂ) • A b.val.1 b.val.2)) * P.Ub b.val.1 b.val.2
    rw [hV _ _ b.2]
  · show movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ' b.val.1 b.val.2 = movedSecond S hG P.Ub P.J A ψ' b.val.1 b.val.2
    have e1 : current (aC S) hG (expMul (aC S) A (pairConfig S q)) b.val.1 b.val.2 = current (aC S) hG (expMul (aC S) A P.Ub) b.val.1 b.val.2 :=
      RetainedSmallField.current_local S hG _ _ _ _ fun c hc => by
        show expU ((Complex.I * aC S) • A c.1 c.2) * _ = expU ((Complex.I * aC S) • A c.1 c.2) * _
        rw [hV _ _ (nbhd_mem S hb hc)]
    have e2 : current (aC S) hG (pairConfig S q) b.val.1 b.val.2 = current (aC S) hG P.Ub b.val.1 b.val.2 :=
      RetainedSmallField.current_local S hG _ _ _ _ fun c hc => hV _ _ (nbhd_mem S hb hc)
    have e3 : D0 (aC S) (pairConfig S q) ψ' b.val.1 b.val.2 = D0 (aC S) P.Ub ψ' b.val.1 b.val.2 := by
      simp only [D0, Dfw, hV _ _ b.2]
    rw [movedSecond_eq, movedSecond_eq, e1, e2, e3, formValue_on S _ hb.1]
    exact congrArg (· + _ + _) (h2 b hb)

/-! ### The covariance of the moves -/

omit [NeZero N] in
/-- **The moved pair is gauge covariant** at the first entry and at the interior bonds: the transform by `u` of the moved pair over `q` with `𝐀` and `ψ'`
is there the moved pair over `q^u` with `Ad_u𝐀` and `Ad_uψ'`. -/
theorem gaugePair_movedPair (hG : G.LieInput) {X : Set Torus} (q : RetainedSmallField.PairOn (N := N) S X) (A : Forms)
    (ψ' : Form0 N (SequenceAverages.N0 S)) {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.complexified) :
    (gaugePair S u (movedPair S hG q A ψ')).1 = (movedPair S hG (gaugePair S u q) (AdF1 u A) (AdF0 u ψ')).1 ∧
      ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
        (gaugePair S u (movedPair S hG q A ψ')).2 b = (movedPair S hG (gaugePair S u q) (AdF1 u A) (AdF0 u ψ')).2 b := by
  refine ⟨funext fun b => ?_, fun b hint => ?_⟩
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show u x * supportedConfigValue S (fineSet S X) (movedPair S hG q A ψ').1 μ x * (u (x + unit _ μ))⁻¹ =
      expU (Complex.I • (((a0 S : ℝ) : ℂ) • Ad (u x) (A μ x))) * pairConfig S (gaugePair S u q) μ x
    rw [configValue_on S _ hb, pairConfig_gaugePair S q u hb]
    show u x * (expU (Complex.I • (((a0 S : ℝ) : ℂ) • A μ x)) * pairConfig S q μ x) * (u (x + unit _ μ))⁻¹ =
      expU (Complex.I • (((a0 S : ℝ) : ℂ) • Ad (u x) (A μ x))) * (u x * pairConfig S q μ x * (u (x + unit _ μ))⁻¹)
    rw [← Ad_smul, ← Ad_smul, ← expU_conj]
    group
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show Ad (u x) (formValue S X (movedPair S hG q A ψ').2 μ x) =
      movedSecond S hG (pairConfig S (gaugePair S u q)) (formValue S X (gaugePair S u q).2) (AdF1 u A) (AdF0 u ψ') μ x
    rw [formValue_on S _ hb]
    show Ad (u x) (movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ' μ x) = _
    have c0 : formValue S X (gaugePair S u q).2 μ x = Ad (u x) (formValue S X q.2 μ x) := by
      rw [formValue_on S _ hb]; rfl
    have hV : ∀ c ∈ nbhd S (μ, x), pairConfig S (gaugePair S u q) c.1 c.2 = (pairConfig S q).gauge u c.1 c.2 :=
      fun c hc => pairConfig_gaugePair S q u (nbhd_mem S hint hc)
    have c1 : current (aC S) hG (pairConfig S (gaugePair S u q)) μ x = Ad (u x) (current (aC S) hG (pairConfig S q) μ x) := by
      rw [RetainedSmallField.current_local S hG _ ((pairConfig S q).gauge u) μ x hV, current_gauge (aC S) hG _ hu]
      rfl
    have c2 : current (aC S) hG (expMul (aC S) (AdF1 u A) (pairConfig S (gaugePair S u q))) μ x =
        Ad (u x) (current (aC S) hG (expMul (aC S) A (pairConfig S q)) μ x) := by
      have k1 := RetainedSmallField.current_local S hG (expMul (aC S) (AdF1 u A) (pairConfig S (gaugePair S u q)))
        (expMul (aC S) (AdF1 u A) ((pairConfig S q).gauge u)) μ x fun c hc =>
          congrArg (expU ((Complex.I * aC S) • AdF1 u A c.1 c.2) * ·) (hV c hc)
      have k2 := congrArg (fun W => current (aC S) hG W μ x) (RetainedSmallField.expMul_gauge S (pairConfig S q) A u)
      exact k1.trans (k2.trans (congrFun (congrFun (current_gauge (aC S) hG (expMul (aC S) A (pairConfig S q)) hu) μ) x))
    have c3 : D0 (aC S) (pairConfig S (gaugePair S u q)) (AdF0 u ψ') μ x = Ad (u x) (D0 (aC S) (pairConfig S q) ψ' μ x) := by
      have h1 : D0 (aC S) (pairConfig S (gaugePair S u q)) (AdF0 u ψ') μ x = D0 (aC S) ((pairConfig S q).gauge u) (AdF0 u ψ') μ x := by
        have h2 : pairConfig S (gaugePair S u q) μ x = (pairConfig S q).gauge u μ x := pairConfig_gaugePair S q u (c := (μ, x)) hb
        simp only [D0, Dfw, h2]
      rw [h1, D0_gauge]
      rfl
    rw [movedSecond_eq, movedSecond_eq, c0, c1, c2, c3]
    simp only [Ad_add, Ad_sub]

/-- **The conditions on the field of a move are invariant** under the transformations with values in `G`. -/
theorem IsMoveField.gauge {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {X : Set Torus} {U V : Cfg} {h : ℝ} {A : Forms}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hn : n ≤ S.k) (hN : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hV : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → V μ x = U.gauge u μ x) (hA : IsMoveField Q n X U h A ψ') :
    IsMoveField Q n X V h (AdF1 u A) (AdF0 u ψ') := by
  have hun : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => G.unitary _ (hu z)
  have e1 : sup0On S X (AdF0 u ψ') = sup0On S X ψ' := congrArg sSup (Set.image_congr fun x _ => GaugeGroup.opNorm_Ad (hu x) _)
  have e2 : holder0On S X n (U.gauge u) Q.βd (AdF0 u ψ') = holder0On S X n U Q.βd ψ' :=
    holderNormOn_gauge_unitary S.L n U u hun Q.βd (fun _ : Unit => ψ') _
  exact ⟨fun μ x => G.Ad_mem_lieC_of_mem (hu x) (hA.form_mem μ x), fun x => G.Ad_mem_lieC_of_mem (hu x) (hA.fun_mem x),
    hA.form.gauge hn (by omega) hu hV, by rw [e1]; exact hA.fun_sup, by rw [holder0On_congr_config hN hV, e2]; exact hA.fun_holder⟩

/-! ### Cauchy's estimate -/

/-- **Cauchy's estimate for the derivative along a move**: if the moved pairs for the parameters `|t| < 2r` belong to the class of the family, the
derivative at `0` of the term along the move is at most `r⁻¹ E₀ e^{-κ d_m(X̂)}` (`eq:far-term`, `eq:far-term-pairs`). -/
theorem TermsOn.norm_deriv_move_le {hG : G.LieInput} {Q : PairSetting hG S} {m : ℕ} {E₀ κ : ℝ}
    {𝔒 : ∀ X : Set Torus, Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)} (T : TermsOn Q m 𝔒 E₀ κ) {X : Set Torus} (hX : IsLocDomain S m X)
    {z : Torus} (hz : z ∈ S.TL m ∩ X) (h𝔒 : pairsOver 𝔒 X ⊆ PairManifold S G X) {q : RetainedSmallField.PairOn (N := N) S X} {A₀ δA : Forms}
    {ψ₀ δψ : Form0 N (SequenceAverages.N0 S)} {r : ℝ} (hr : 0 < r)
    {U : SupportedConfig S (fineSet S X) N} (hmem : ∀ t : ℂ, ‖t‖ < 2 * r → (movedPair S hG q (A₀ + t • δA) (ψ₀ + t • δψ), U) ∈ 𝔒 X) :
    ‖deriv (fun t : ℂ => T.E X (movedPair S hG q (A₀ + t • δA) (ψ₀ + t • δψ)) z) 0‖ ≤ 1 / r * (E₀ * Real.exp (-κ * linearSize S m X)) := by
  have h1 : DifferentiableOn ℂ (fun t : ℂ => T.E X (movedPair S hG q (A₀ + t • δA) (ψ₀ + t • δψ)) z) (ball 0 (2 * r)) :=
    T.differentiableOn hX hz h𝔒 isOpen_ball (f := fun t : ℂ => movedPair S hG q (A₀ + t • δA) (ψ₀ + t • δψ))
      (fun t _ => (movedPair_coords_differentiableAt hG (fun _ => q) (fun t : ℂ => A₀ + t • δA) (fun t : ℂ => ψ₀ + t • δψ)
        (differentiableAt_const _) ((differentiableAt_const _).add (differentiableAt_id.smul_const δA))
        ((differentiableAt_const _).add (differentiableAt_id.smul_const δψ))).differentiableWithinAt)
      fun t ht => hmem t (mem_ball_zero_iff.1 ht)
  refine FarTerms.far_term hr ((h1.mono ?_).diffContOnCl) fun t ht => T.bound X hX z hz _ ⟨U, hmem t ?_⟩
  · rw [closure_ball 0 hr.ne']
    exact closedBall_subset_ball (by linarith only [hr])
  · rw [mem_sphere_zero_iff_norm.1 ht]
    linarith only [hr]

/-! ### The proposition -/

/-- **`prop:far-terms-pairs`.** Let `(𝐔, 𝐉)` be a pair which is joined within `𝔈°_{m'}(Y; ρ̄)`, `Y` interior, whose restriction to `X̂ ⊂ Y`, `X̂ ∈ 𝐃_m`, `m < m'`, is with its
gauge field as the real part a representative of `𝔘^c_m(X̂; α₀/2, α₁/2)`. Let `𝐀₀`, `ψ'₀` and `rδ𝐀`, `rδψ'` have the numbers `eq:shift-domain` at most
`ρ̄₂/3` and `α₂/3`. Then for `|t| < 2r` the pairs moved by `𝐀₀ + tδ𝐀`, `ψ'₀ + tδψ'` are pairs of `𝔓_m(X̂)`, and the derivative of a term along them is at
most `r⁻¹ E₀ e^{-κ d_m(X̂)}`. -/
theorem far_terms_pairs (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 28 ≤ S.L → 1 ≤ S.mM →
    ∀ {ρ : StepRadii} {r₀ r₁ c : ℝ}, (ρ.const r₀ r₁ c).IsValid N S.L → ∀ {𝓡 𝓡₀ : Set (Root S N)} {P : PairData S N} {F : BaseForms N S} {m' : ℕ}
      {Y : Set (Tor (ellT S.L S.mT))}, JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m' Y p} (P, F) → m' ≤ S.k →
    ∀ {m : ℕ}, m < m' → 4 * (S.L ^ m + 2) < SequenceAverages.N0 S → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {X : Set (Tor (ellT S.L S.mT))}, X ⊆ Y → ∀ {A' : XBonds S X → Mat},
      PairSpaceRep Q m X (α₀ / 2) (α₁ / 2) (α₀ / 2) (restrictPair S X P.Ub P.J) (restrictSupport S (fineSet S X) P.U) A' →
    ∀ {A₀ δA : Form1 N (SequenceAverages.N0 S)} {ψ₀ δψ : Form0 N (SequenceAverages.N0 S)} {r : ℝ}, 0 < r →
      IsMoveField Q m X P.U (min (c * r₀) (c₁₅ * min α₀ α₁) / 3) A₀ ψ₀ →
      IsMoveField Q m X P.U (min (c * r₀) (c₁₅ * min α₀ α₁) / 3) (((r : ℝ) : ℂ) • δA) (((r : ℝ) : ℂ) • δψ) →
      (∀ t : ℂ, ‖t‖ < 2 * r → (movedPair S hG (restrictPair S X P.Ub P.J) (A₀ + t • δA) (ψ₀ + t • δψ), restrictSupport S (fineSet S X) P.U) ∈
        derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X) ∧
      ∀ {E₀ κ : ℝ} (T : TermsOn Q m (derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁) E₀ κ), IsLocDomain S m X → ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL m ∩ X →
        ‖deriv (fun t : ℂ => T.E X (movedPair S hG (restrictPair S X P.Ub P.J) (A₀ + t • δA) (ψ₀ + t • δψ)) z) 0‖ ≤
          1 / r * (E₀ * Real.exp (-κ * linearSize S m X)) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hSS⟩ := space_stability_ii G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hMc hL hM ρ r₀ r₁ c hρ 𝓡 𝓡₀ P F m' Y hP hPk m hm hN α₀ α₁ hα₀ hα₁ hα₀a hα₁a X hXP A' hrep A₀ δA ψ₀ δψ r hr
    hA₀ hδA
  have hh : 0 ≤ min (c * r₀) (c₁₅ * min α₀ α₁) := le_min (mul_nonneg hρ.c_nonneg (hρ.ρ₀_nonneg 0)) (mul_nonneg hc₁₅.le (le_min hα₀ hα₁))
  have hline : ∀ t : ℂ, ‖t‖ < 2 * r → IsMoveField Q m X P.U (min (c * r₀) (c₁₅ * min α₀ α₁)) (A₀ + t • δA) (ψ₀ + t • δψ) :=
    fun t ht => hA₀.line hh hr hδA ht
  have hmem : ∀ t : ℂ, ‖t‖ < 2 * r → (movedPair S hG (restrictPair S X P.Ub P.J) (A₀ + t • δA) (ψ₀ + t • δψ), restrictSupport S (fineSet S X) P.U) ∈
      derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := fun t ht => by
    have hA := hline t ht
    have h1 := hP.move_deep hComplex hL hM hρ hPk hm hXP
      (⟨hA.form_mem, hA.fun_mem, ⟨hA.form.sup.trans (min_le_left _ _), hA.form.grad.trans (min_le_left _ _),
        hA.form.holder.trans (min_le_left _ _)⟩, hA.fun_sup.trans (min_le_left _ _), hA.fun_holder.trans (min_le_left _ _)⟩)
    have hA2 := hA.congr_config hN (U' := supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) P.U)) fun μ x hx =>
      (supportedConfigValue_restrict_apply X P.U μ x hx).symm
    have h4 := (hSS S Q hSL hSame hϱ hMc (hm.le.trans hPk) hα₀ hα₁ hα₀a hα₁a hrep _ hA2.form_mem _ hA2.fun_mem (min_le_right _ _) hA2.form.sup
      hA2.form.grad hA2.form.holder hA2.fun_sup hA2.fun_holder).1
    have h5 := movedPair_eq_move hG P (q := restrictPair S X P.Ub P.J) rfl (fun _ _ => rfl) m P.Ω (A₀ + t • δA) (ψ₀ + t • δψ)
    exact ⟨_, _, h1, h5.1, h5.2, rfl, _, h4⟩
  exact ⟨hmem, fun T hX z hz => T.norm_deriv_move_le hX hz
    (fun q hq => pairSpace₂_manifold hComplex (derivedPairs_subset X hq)) hr hmem⟩

end CoreLean.WilsonLoop

end
