module

public import CoreLean.MinSums4
public import CoreLean.SFGaugeTransfer
public import CoreLean.FieldBoundsCongr
public import CoreLean.LR3
public import CoreLean.DT4b
public import CoreLean.FieldPairMem
public import CoreLean.CovGaugeIIIb

@[expose] public section

/-! # `lem:minimal-sums`, MS5: the transforms of the moved pairs by `G`-valued gauge transformations

BALABAN_CORE.tex, proof of `lem:minimal-sums`(i): "the pairs of `U_j(e^{iB}) = (e^{ia₀𝓗_j(B)})^{w_B}` are the transforms
of the pairs `𝔭_X(B)` by `w_B`, with values in `G`, the current being covariant; they lie in the spaces". Here the pair
of `(e^{ia₀𝓗})^w` is put in the space as the moved pair over the pure gauge `id^w`: `(e^{ia₀𝓗})^w = e^{ia₀Ad_w𝓗}·id^w`
(`expMul_gauge`), the base `(id^w, 0)|_X` is a representative of `𝔘^c_j(X; ½α₀, ½α₁)` (`pureGauge_rep`, MS4), and the
field `Ad_w𝓗` has, at the real part `id^w`, the bounds `eq:shift-domain` which `𝓗` has at `id`
(`fieldBounds_pureGauge`). So `prop:space-stability`(ii) puts the moved pair in `𝔘^c_j(X; α₀, α₁)`; the pair of
`(e^{ia₀𝓗})^w` has its first entry and its second entry at the interior bonds (`moved_second_current`), so it lies in
the space too (`pairSpace₂_of_interior`).

The bounds at `id^w`: `‖Ad_w𝓗‖ = ‖𝓗‖` (`Ad_w` is an isometry of the operator norm for unitary `w`);
`∇_{id^w}Ad_w𝓗 = Ad_w∇_{id}𝓗` (`Dfw_gauge`); the Hölder quotients of `Ad_w f` with the transports of `U^w` are those of
`f` with the transports of `U` (`holderNormOn_gauge_unitary`, the restricted form of `holderNorm_gauge_unitary`); and
the bounds over `X` read the real part on the bonds of `X` only (`supGradOn_restrict`, `holderGradOn_congrU`: the
paths of the Hölder quotients run in the boxes of their pairs, `hol_of_pairBox`).

* `holderGradOn_congrU`, `holderNormOn_gauge_unitary`, `fieldBounds_pureGauge`, `gauge_field_pair_mem`,
  `gauge_field_pair_classes`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom}

omit [NeZero N] in
/-- **The Hölder numbers of the gradient over `X` read the real part on the bonds of `X` only**: the gradients at the
two sites of a pair whose box lies in `X` read the bonds of their plaquettes, which lie in `X` (`pair_bonds_of_box`),
and the shortest paths between them run in the box (`hol_of_pairBox`). -/
theorem holderGradOn_congrU {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hjk : j ≤ S.k)
    (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S) {V V' : Config N (SequenceAverages.N0 S)} {β : ℝ}
    {A : Form1 N (SequenceAverages.N0 S)} (hV : ∀ μ y, y ∈ bondsOf (fineSet S X) μ → V μ y = V' μ y) :
    holderGradOn S X j V β A = holderGradOn S X j V' β A := by
  have key : ∀ (i : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))),
      pairBox S (squareOffsets i.1 i.2) (squareOffsets_nonempty _ _) x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ j →
      Transports.IsShortest x x' γ →
      Transports.gradU (aC S) V A i x = Transports.gradU (aC S) V' A i x ∧
        Transports.gradU (aC S) V A i x' = Transports.gradU (aC S) V' A i x' ∧ V.hol γ = V'.hol γ := by
    rintro ⟨μ, ν⟩ x x' γ hP hd hγ
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := pair_bonds_of_box S hP (by omega)
    refine ⟨?_, ?_, hol_of_pairBox S (squareOffsets_nonempty μ ν) (by simp [squareOffsets]) hγ
      (fourD1_lt S hjk hd) hP hV⟩
    · simp only [Transports.gradU, Dfw]
      rw [hV μ x ⟨a1.1, a2.1⟩]
    · simp only [Transports.gradU, Dfw]
      rw [hV μ x' ⟨b1.1, b2.1⟩]
  have hset : holderTermsOn S.L j V β (Transports.gradU (aC S) V A)
      (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) =
      holderTermsOn S.L j V' β (Transports.gradU (aC S) V' A)
      (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) := by
    ext t
    constructor
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      obtain ⟨e1, e2, e3⟩ := key i x x' γ hP hd hγ
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e1, e2, e3]⟩
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      obtain ⟨e1, e2, e3⟩ := key i x x' γ hP hd hγ
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e1, e2, e3]⟩
  rw [holderGradOn, holderGradOn, holderNormOn, holderNormOn, hset]

omit [NeZero N] in
/-- **The restricted Hölder numbers are invariant under a unitary gauge transformation**: `‖Ad_uf‖^{U^u}_{β,P} =
‖f‖^U_{β,P}` (along a shortest path `γ` from `x` to `x'`, `U^u(γ) = u(x)U(γ)u(x')⁻¹`), as `holderNorm_gauge_unitary`. -/
theorem holderNormOn_gauge_unitary {n : ℕ} [NeZero n] {ι : Type*} (L j : ℕ) (U : Config N n) (u : Site n → GLN)
    (hu : ∀ z, ((u z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (β : ℝ) (f : ι → Site n → Mat)
    (P : ι → Site n → Site n → Prop) :
    holderNormOn L j (U.gauge u) β (fun i x => Ad (u x) (f i x)) P = holderNormOn L j U β f P := by
  have key : ∀ (i : ι) (x x' : Site n) (γ : List (Bond n)), Transports.IsShortest x x' γ →
      ‖Ad ((U.gauge u).hol γ) (Ad (u x') (f i x')) - Ad (u x) (f i x)‖ = ‖Ad (U.hol γ) (f i x') - f i x‖ := by
    intro i x x' γ hγ
    have he : endpt x γ = x' := by rw [SFBounds.endpt_eq_pend]; exact hγ.2.1
    have hh : (U.gauge u).hol γ = u x * U.hol γ * (u x')⁻¹ := by
      have := RegularAverages.hol_gauge U u γ x (SFBounds.chain_of_isPath γ x hγ.1)
      rw [he] at this; exact this
    have e1 : Ad ((U.gauge u).hol γ) (Ad (u x') (f i x')) = Ad (u x) (Ad (U.hol γ) (f i x')) := by
      rw [hh]; exact Ad_gauge (u x) (U.hol γ) (u x') (f i x')
    rw [e1, ← Ad_sub]
    exact SupportCont.opNorm_Ad_unitary (hu x) _
  have hT : holderTermsOn L j (U.gauge u) β (fun i x => Ad (u x) (f i x)) P = holderTermsOn L j U β f P := by
    refine Set.ext fun t => ⟨?_, ?_⟩
    · rintro ⟨i, x, x', γ, hP, hxx, hd, hγ, rfl⟩
      exact ⟨i, x, x', γ, hP, hxx, hd, hγ, by rw [key i x x' γ hγ]⟩
    · rintro ⟨i, x, x', γ, hP, hxx, hd, hγ, rfl⟩
      exact ⟨i, x, x', γ, hP, hxx, hd, hγ, by rw [key i x x' γ hγ]⟩
  unfold holderNormOn
  rw [hT]

/-- **The bounds `eq:direct-field` of `Ad_w𝓗` at the real part `id^w` are those of `𝓗` at `id`**, for `w` with values in
`G` (see the module documentation). -/
theorem fieldBounds_pureGauge {G : GaugeGroup N} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hjk : j ≤ S.k)
    (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S) {w : Site (SequenceAverages.N0 S) → GLN}
    (hw : ∀ x, w x ∈ G.carrier) {βd h : ℝ} {H : Form1 N (SequenceAverages.N0 S)}
    (hF : FieldBounds S X j (fun _ _ => 1) βd h H) :
    FieldBounds S X j (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (pureGauge w))) βd h
      (AdF1 w H) := by
  have hu : ∀ z, ((w z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => G.unitary _ (hw z)
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hV : ∀ μ y, y ∈ bondsOf (fineSet S X) μ →
      supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (pureGauge w)) μ y = pureGauge w μ y :=
    fun μ y hy => support_config_value_on S _ (pureGauge w) μ y hy
  -- the gradients
  have hgrad : ∀ i : Fin 4 × Fin 4, Transports.gradU (aC S) (pureGauge w) (AdF1 w H) i =
      fun x => Ad (w x) (Transports.gradU (aC S) (fun _ _ => (1 : GLN)) H i x) := fun i => by
    show Dfw (aC S) (Config.gauge (fun _ _ => (1 : GLN)) w) i.1 (AdF0 w (H i.2)) = _
    rw [Dfw_gauge]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have e : sup1On S X (AdF1 w H) = sup1On S X H := by
      unfold sup1On supOn
      exact congrArg sSup (Set.image_congr fun q _ => SupportCont.opNorm_Ad_unitary (hu q.2) _)
    rw [e]; exact hF.sup
  · have e : supGradOn S X (pureGauge w) (AdF1 w H) = supGradOn S X (fun _ _ => 1) H := by
      unfold supGradOn supOn
      refine congrArg sSup (Set.image_congr fun q _ => ?_)
      rw [hgrad]
      exact SupportCont.opNorm_Ad_unitary (hu q.2.2) _
    have hle := supGradOn_restrict (S := S) (X := X) (Y := X) subset_rfl hV (A := AdF1 w H) (A' := AdF1 w H)
      (fun _ _ _ => rfl)
    rw [e] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hF.grad
  · have e1 := holderGradOn_congrU (β := βd) (A := AdF1 w H) hjk hN hV
    have e2 : holderGradOn S X j (pureGauge w) βd (AdF1 w H) = holderGradOn S X j (fun _ _ => 1) βd H := by
      unfold holderGradOn
      rw [show Transports.gradU (aC S) (pureGauge w) (AdF1 w H) =
        fun i x => Ad (w x) (Transports.gradU (aC S) (fun _ _ => (1 : GLN)) H i x) from funext hgrad]
      exact holderNormOn_gauge_unitary S.L j _ w hu βd _ _
    rw [e1, e2]
    exact hF.holder

/-- **The pair of `(e^{ia₀𝐀})^w` lies in `𝔘^c_j(X; α₀, α₁)`** for every set `X` and every `w` with values in `G`, if the
first three quantities of `eq:shift-domain` of `𝐀` on `X` are at most `c₁₅ min{α₀, α₁}` (see the module
documentation). The number `a₆` is at most that of `prop:space-stability`(ii) and the smallness numbers of
`lem:critical-membership` for the pure gauges. -/
theorem gauge_field_pair_mem (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (X : Set (Tor (ellT S.L S.mT))) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG),
      FieldBounds S X j (fun _ _ => 1) Q.βd (c₁₅ * min α₀ α₁) (liftForm hG A) →
    ∀ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) →
      currentPair S hG X ((expMul (aC S) (liftForm hG A) (fun _ _ => 1)).gauge w) ∈ pairSpace₂ Q j X α₀ α₁ := by
  classical
  obtain ⟨a₆s, c₁₅, ha₆s, hc₁₅, hSS⟩ := space_stability_ii G hG hGc hconn R₀ P₀ hP₀
  have hh : 1 ≤ hS R₀ := by
    have := R₀.three_le_L
    show 1 ≤ (R₀.L - 1) / 2
    omega
  obtain ⟨c, hc, hPG⟩ := pureGauge_rep G hG hGc hconn (hS R₀) hh
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, haV1, hB₃, -⟩ := hP₀'
  have hL0 : (0 : ℝ) < R₀.L := by have := R₀.Lpos; exact_mod_cast this
  have hL2 : (0 : ℝ) < (R₀.L : ℝ) ^ 2 := by positivity
  have hB₃0 : (0 : ℝ) < P₀.B₃ := lt_of_lt_of_le zero_lt_one hB₃
  -- the number `a₆`
  obtain ⟨a₆, ha₆d⟩ : ∃ a₆ : ℝ, a₆ = min a₆s (min c (min (c / (R₀.L : ℝ) ^ 2)
      (min (c / ((R₀.L : ℝ) ^ 2 * P₀.B₃)) (min (P₀.aV1' / P₀.C_d') P₀.aV1)))) := ⟨_, rfl⟩
  have ha₆ : 0 < a₆ := by
    rw [ha₆d]
    have := P₀.aV1'_pos
    have := P₀.C_d'_pos
    exact lt_min ha₆s (lt_min hc (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) haV1))))
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hj α₀ α₁ hα₀ hα₁ hα₀a hα₁a X A hF w hw
  have eaV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have eB₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have eCd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have eaV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hα₀s : α₀ ≤ a₆s := hα₀a.trans (by rw [ha₆d]; exact min_le_left _ _)
  have hα₁s : α₁ ≤ a₆s := hα₁a.trans (by rw [ha₆d]; exact min_le_left _ _)
  have hα₀c : α₀ ≤ c := hα₀a.trans (by rw [ha₆d]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hα₀L : α₀ ≤ c / (R₀.L : ℝ) ^ 2 := hα₀a.trans (by
    rw [ha₆d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα₀B : α₀ ≤ c / ((R₀.L : ℝ) ^ 2 * P₀.B₃) := hα₀a.trans (by
    rw [ha₆d]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hα₀d : α₀ ≤ P₀.aV1' / P₀.C_d' := hα₀a.trans (by
    rw [ha₆d]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hα₀v : α₀ ≤ P₀.aV1 := hα₀a.trans (by
    rw [ha₆d]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have hSL' : (S.L : ℝ) = R₀.L := by rw [hSL]
  have hP : Q.P.Good := DerivedConstants.good_of_sameNumbers hSL hSame hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hρ : 0 ≤ c₁₅ * min α₀ α₁ := mul_nonneg hc₁₅.le (le_min hα₀.le hα₁.le)
  -- the numbers of the sequence
  have hmc1 : 1 ≤ S.L ^ Q.mc := Nat.one_le_pow _ _ S.Lpos
  have hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    calc 2 * S.L ≤ 2 * (27 + S.L) := by omega
      _ ≤ 2 * (27 + S.L) * S.L ^ Q.mc := Nat.le_mul_of_pos_right _ hmc1
      _ ≤ S.L ^ S.mM := hM
      _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ (by have := S.one_le_R; omega)
  have hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S := by
    have hk1 : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
    have hjk' : S.L ^ j ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos hj
    have h60 : 60 ≤ S.L ^ S.mT := by
      have := S.three_le_L
      calc 60 ≤ 2 * (27 + S.L) := by omega
        _ ≤ 2 * (27 + S.L) * S.L ^ Q.mc := Nat.le_mul_of_pos_right _ hmc1
        _ ≤ S.L ^ S.mM := hM
        _ ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.Lpos S.mM_le
    have hprod : 60 * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ h60
    rw [SequenceAverages.N0_eq, pow_add]
    generalize S.L ^ S.mT * S.L ^ S.k = P at hprod ⊢
    omega
  -- the base: the pure gauge `id^w` in `𝔘^c_j(X; ½α₀, ½α₁)`
  have hLα : (S.L : ℝ) ^ 2 * (α₀ / 2) ≤ c := by
    rw [hSL']
    have h1 : (R₀.L : ℝ) ^ 2 * α₀ ≤ c := by
      have := mul_le_mul_of_nonneg_left hα₀L hL2.le
      rwa [mul_div_cancel₀ _ hL2.ne'] at this
    have h2 : (R₀.L : ℝ) ^ 2 * (α₀ / 2) ≤ (R₀.L : ℝ) ^ 2 * α₀ :=
      mul_le_mul_of_nonneg_left (by linarith only [hα₀]) hL2.le
    linarith only [h1, h2]
  have hBα : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (α₀ / 2))) ≤ c := by
    rw [hSL', eB₃, show 2 * (α₀ / 2) = α₀ by ring, ← mul_assoc]
    have hpos : (0 : ℝ) < (R₀.L : ℝ) ^ 2 * P₀.B₃ := mul_pos hL2 hB₃0
    have := mul_le_mul_of_nonneg_left hα₀B hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have hCdα : Q.P.C_d' * (2 * (α₀ / 2)) ≤ Q.P.aV1' := by
    rw [eCd', eaV1', show 2 * (α₀ / 2) = α₀ by ring]
    have hpos := P₀.C_d'_pos
    have := mul_le_mul_of_nonneg_left hα₀d hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have hvα : 2 * (α₀ / 2) ≤ Q.P.aV1 := by
    rw [eaV1, show 2 * (α₀ / 2) = α₀ by ring]; exact hα₀v
  have hrep := hPG S (by show (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]) Q hP hM hϱ hRMS w hw j hj X (α₀ / 2)
    (by positivity) (by linarith only [hα₀c, hα₀]) hLα hBα hCdα hvα (α₁ / 2) (by positivity)
  -- the field `Ad_w𝓗` at the real part `id^w`
  have hFw := fieldBounds_pureGauge hj hN hw hF
  have hAmem : ∀ μ x, AdF1 w (liftForm hG A) μ x ∈ G.lieC := fun μ x =>
    GaugeGroup.Ad_mem_lieC hG (hComplex (hw x)) (A μ x).2
  have hmv := (hSS S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀s hα₁s hrep (AdF1 w (liftForm hG A)) hAmem 0
    (fun _ => (G.lieCSubmodule hG).zero_mem) le_rfl hFw.sup hFw.grad hFw.holder
    (by rw [sup0On_zero, mul_zero]; exact hρ) (by rw [holder0On_zero, mul_zero]; exact hρ)).2
  -- `(e^{ia₀𝓗})^w = e^{ia₀Ad_w𝓗}id^w`
  have hE : (expMul (aC S) (liftForm hG A) (fun _ _ => 1)).gauge w =
      expMul (aC S) (AdF1 w (liftForm hG A)) (pureGauge w) :=
    (expMul_gauge (S := S) (fun _ _ => (1 : GLN)) (liftForm hG A) w).symm
  rw [hE]
  have h1 : (currentPair S hG X (expMul (aC S) (AdF1 w (liftForm hG A)) (pureGauge w))).1 =
      (movedPair S hG (restrictPair S X (pureGauge w) (current (aC S) hG (pureGauge w))) (AdF1 w (liftForm hG A))
        0).1 := by
    show restrictSupport S (fineSet S X) (expMul (aC S) (AdF1 w (liftForm hG A)) (pureGauge w)) =
      restrictSupport S (fineSet S X) (MovedPlaquette.move (pairConfig S (restrictPair S X (pureGauge w)
        (current (aC S) hG (pureGauge w)))) (AdF1 w (liftForm hG A)) (a0 S))
    refine restrictSupport_congr fun μ x hx => ?_
    show expU ((Complex.I * aC S) • AdF1 w (liftForm hG A) μ x) * pureGauge w μ x =
      expU (Complex.I • (((a0 S : ℝ) : ℂ) • AdF1 w (liftForm hG A) μ x)) *
        supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (pureGauge w)) μ x
    rw [support_config_value_on S _ (pureGauge w) μ x hx, smul_smul]
  have h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
      (currentPair S hG X (expMul (aC S) (AdF1 w (liftForm hG A)) (pureGauge w))).2 b =
        (movedPair S hG (restrictPair S X (pureGauge w) (current (aC S) hG (pureGauge w)))
          (AdF1 w (liftForm hG A)) 0).2 b := fun b hb =>
    (moved_second_current (S := S) hG (X := X) (pureGauge w) (AdF1 w (liftForm hG A)) b.val.1 b.val.2 hb).symm
  have hmem : ∀ b, (currentPair S hG X (expMul (aC S) (AdF1 w (liftForm hG A)) (pureGauge w))).2 b ∈ G.lieC := by
    rw [← hE]
    intro b
    show current (aC S) hG ((expMul (aC S) (liftForm hG A) (fun _ _ => 1)).gauge w) b.val.1 b.val.2 ∈ G.lieC
    rw [current_gauge_of_mem_carrier (aC S) hG _ hw]
    exact GaugeGroup.Ad_mem_lieC hG (hComplex (hw _)) ((fieldPair_manifold hG X A) b).2
  exact pairSpace₂_of_interior S hmv h1 h2 hmem

/-- **The pair of `(e^{ia₀𝐀})^w` lies in every class of pairs**, under the hypotheses of `gauge_field_pair_mem`. -/
theorem gauge_field_pair_classes (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (X : Set (Tor (ellT S.L S.mT))) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG),
      FieldBounds S X j (fun _ _ => 1) Q.βd (c₁₅ * min α₀ α₁) (liftForm hG A) →
    ∀ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) →
      InClasses Q j X α₀ α₁ (currentPair S hG X ((expMul (aC S) (liftForm hG A) (fun _ _ => 1)).gauge w)) := by
  obtain ⟨a, c, ha, hc, h⟩ := gauge_field_pair_mem G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a', c', ha', hc', h'⟩ := field_pair_mem_dom G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min a a', min c c', lt_min ha ha', lt_min hc hc', ?_⟩
  intro S Q hSL hSame hϱ hM j hj α₀ α₁ hα₀ hα₁ hα₀a hα₁a X A hF w hw
  have hm := (lt_min hα₀ hα₁).le
  have b : ∀ {x : ℝ}, min c c' ≤ x → FieldBounds S X j (fun _ _ => 1) Q.βd (x * min α₀ α₁) (liftForm hG A) := fun hx =>
    have hx' := mul_le_mul_of_nonneg_right hx hm
    ⟨hF.sup.trans hx', hF.grad.trans hx', hF.holder.trans hx'⟩
  have h1 := h S Q hSL hSame hϱ hM hj hα₀ hα₁ (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) X A (b (min_le_left _ _)) w hw
  have h2 : InClasses Q j X α₀ α₁ (currentPair S hG X (expMul (aC S) (liftForm hG A) (fun _ _ => 1))) :=
    ⟨(h' S Q hSL hSame hϱ hM hj hα₀.le hα₁.le (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) (.full Q j α₀ α₁) X A
      (b (min_le_right _ _))).1, fun 𝔡 => (h' S Q hSL hSame hϱ hM hj hα₀.le hα₁.le (hα₀a.trans (min_le_right _ _))
        (hα₁a.trans (min_le_right _ _)) 𝔡 X A (b (min_le_right _ _))).2⟩
  have e := currentPair_gauge S hG X (expMul (aC S) (liftForm hG A) (fun _ _ => 1)) w fun x =>
    AverageHolo.carrier_le_complexified G hGc hconn (hw x)
  rw [← e] at h1 ⊢
  exact h2.gauge hw h1

end RetainedSmallField
end CoreLean

end
