module

public import CoreLean.MinSums5
public import CoreLean.WilsonLoop.Core.OldTermDomain
public import CoreLean.WilsonLoop.Core.StepRepReal

@[expose] public section

/-!
# The families of forms through a pair

Core (`BALABAN_CORE.tex`), `def:other-terms`, "Continuation along a formation": the condition that the moved pairs over a pair, and over a family of forms
which joins it to real pairs, lie in the domain of an old term (`MovesInto`).

* `MovesInto.of_isReal`: the constant family through a real pair.
* `MovesInto.of_second`: the condition does not depend on the choice of the forms `K`, `ψ`, `p` of the second entry.
* `MovesInto.gauge`: the condition at the transform by a gauge transformation with values in `G`.
-/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} {β t t' : ℝ}
  {V V' : Config N (SequenceAverages.N0 S)} {P P' : BaseForms N S}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-! ### Linear combinations of forms -/

/-- The forms `P + cP'`. -/
def BaseForms.comb (P : BaseForms N S) (c : ℂ) (P' : BaseForms N S) : BaseForms N S where
  A := fun μ x => P.A μ x + c • P'.A μ x
  K := fun μ ν x => P.K μ ν x + c • P'.K μ ν x
  ψ := fun x => P.ψ x + c • P'.ψ x
  p := fun μ x => P.p μ x + c • P'.p μ x
  base := P.base

omit [NeZero N] in
/-- **The numbers of `P + cP'`** are at most the sums of the numbers, for `|c| ≤ 1`. -/
theorem BaseNums.comb (hG : G.LieInput) (h : BaseNums G S X n β t V P) (h' : BaseNums G S X n β t' V P') {c : ℂ} (hc : ‖c‖ ≤ 1) :
    BaseNums G S X n β (t + t') V (P.comb c P') := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hd : ∀ x x' : Fine, 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) := fun x x' => by positivity
  have key : ∀ {s : ℝ} (_ : 0 ≤ s) {M M' : Mat}, s * ‖M‖ ≤ t → s * ‖M'‖ ≤ t' → s * ‖M + c • M'‖ ≤ t + t' := fun {s} hs {M M'} h1 h2 => by
    have h3 : ‖c • M'‖ ≤ ‖M'‖ := by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hc
    have h4 := mul_le_mul_of_nonneg_left ((norm_add_le M (c • M')).trans (add_le_add le_rfl h3)) hs
    rw [mul_add] at h4
    exact h4.trans (add_le_add h1 h2)
  have hm : ∀ {M M' : Mat}, M ∈ G.lieC → M' ∈ G.lieC → M + c • M' ∈ G.lieC := fun h1 h2 =>
    (G.lieCSubmodule hG).add_mem h1 ((G.lieCSubmodule hG).smul_mem c h2)
  have hdiff : ∀ (W : (Mat)ˣ) (M₁ M₂ M₁' M₂' : Mat), Ad W (M₁ + c • M₁') - (M₂ + c • M₂') = (Ad W M₁ - M₂) + c • (Ad W M₁' - M₂') :=
    fun W M₁ M₂ M₁' M₂' => by rw [Ad_add, Ad_smul, smul_sub]; abel
  refine ⟨fun μ x => hm (h.A_mem μ x) (h'.A_mem μ x), fun μ ν x => hm (h.K_mem μ ν x) (h'.K_mem μ ν x), fun x => hm (h.ψ_mem x) (h'.ψ_mem x),
    fun μ x => hm (h.p_mem μ x) (h'.p_mem μ x), fun μ ν x => ?_, add_nonneg h.nonneg h'.nonneg,
    fun μ x hx => key hsp.le (h.A_sup μ x hx) (h'.A_sup μ x hx), fun μ ν x hx => ?_,
    fun μ ν x hμν hx => key (by positivity) (h.K_sup μ ν x hμν hx) (h'.K_sup μ ν x hμν hx), fun μ ν x x' γ h1 h2 h3 h4 h5 => ?_,
    fun x hx => key (by positivity) (h.ψ_sup x hx) (h'.ψ_sup x hx), fun x x' γ h1 h2 h3 h4 => ?_,
    fun μ x hx => key (by positivity) (h.p_sup μ x hx) (h'.p_sup μ x hx)⟩
  · show P.K ν μ x + c • P'.K ν μ x = -(P.K μ ν x + c • P'.K μ ν x)
    rw [h.skew μ ν x, h'.skew μ ν x, smul_neg, neg_add]
  · have e : Transports.gradU (aC S) V (P.comb c P').A (μ, ν) x = Transports.gradU (aC S) V P.A (μ, ν) x + c • Transports.gradU (aC S) V P'.A (μ, ν) x := by
      show (aC S)⁻¹ • (Ad (V μ x) (P.A ν (x + unit _ μ) + c • P'.A ν (x + unit _ μ)) - (P.A ν x + c • P'.A ν x)) =
        (aC S)⁻¹ • (Ad (V μ x) (P.A ν (x + unit _ μ)) - P.A ν x) + c • ((aC S)⁻¹ • (Ad (V μ x) (P'.A ν (x + unit _ μ)) - P'.A ν x))
      rw [hdiff, smul_add, smul_comm c]
    rw [e]; exact key (by positivity) (h.A_grad μ ν x hx) (h'.A_grad μ ν x hx)
  · show _ * (_ * ‖Ad (V.hol γ) (P.K μ ν x' + c • P'.K μ ν x') - (P.K μ ν x + c • P'.K μ ν x)‖) ≤ _
    rw [hdiff, ← mul_assoc]
    refine key (mul_nonneg (by positivity) (hd x x')) ?_ ?_
    · rw [mul_assoc]; exact h.K_holder μ ν x x' γ h1 h2 h3 h4 h5
    · rw [mul_assoc]; exact h'.K_holder μ ν x x' γ h1 h2 h3 h4 h5
  · show _ * (_ * ‖Ad (V.hol γ) (P.ψ x' + c • P'.ψ x') - (P.ψ x + c • P'.ψ x)‖) ≤ _
    rw [hdiff, ← mul_assoc]
    refine key (mul_nonneg (by positivity) (hd x x')) ?_ ?_
    · rw [mul_assoc]; exact h.ψ_holder x x' γ h1 h2 h3 h4
    · rw [mul_assoc]; exact h'.ψ_holder x x' γ h1 h2 h3 h4

omit [NeZero N] in
/-- The second entry of `P + cP'`. -/
theorem BaseForms.second_comb (P : BaseForms N S) (c : ℂ) (P' : BaseForms N S) (V : Cfg) (μ : Fin 4) (x : Fine) :
    (P.comb c P').second V μ x = P.second V μ x + c • P'.second V μ x := by
  have e1 : Ds2 (aC S) V (P.comb c P').K μ x = Ds2 (aC S) V P.K μ x + c • Ds2 (aC S) V P'.K μ x := by
    show (∑ ν, if ν ≠ μ then Dbw (aC S) V ν ((P.comb c P').K ν μ) x else 0) =
      (∑ ν, if ν ≠ μ then Dbw (aC S) V ν (P.K ν μ) x else 0) + c • ∑ ν, if ν ≠ μ then Dbw (aC S) V ν (P'.K ν μ) x else 0
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · show (aC S)⁻¹ • (Ad (V.val ⟨x, ν, false⟩) (P.K ν μ (x - unit _ ν) + c • P'.K ν μ (x - unit _ ν)) - (P.K ν μ x + c • P'.K ν μ x)) =
        (aC S)⁻¹ • (Ad (V.val ⟨x, ν, false⟩) (P.K ν μ (x - unit _ ν)) - P.K ν μ x) +
          c • ((aC S)⁻¹ • (Ad (V.val ⟨x, ν, false⟩) (P'.K ν μ (x - unit _ ν)) - P'.K ν μ x))
      rw [Ad_add, Ad_smul, smul_comm c, ← smul_add]
      congr 1
      rw [smul_sub]
      abel
    · rw [smul_zero, add_zero]
  have e2 : D0 (aC S) V (P.comb c P').ψ μ x = D0 (aC S) V P.ψ μ x + c • D0 (aC S) V P'.ψ μ x := by
    show (aC S)⁻¹ • (Ad (V μ x) (P.ψ (x + unit _ μ) + c • P'.ψ (x + unit _ μ)) - (P.ψ x + c • P'.ψ x)) =
      (aC S)⁻¹ • (Ad (V μ x) (P.ψ (x + unit _ μ)) - P.ψ x) + c • ((aC S)⁻¹ • (Ad (V μ x) (P'.ψ (x + unit _ μ)) - P'.ψ x))
    rw [Ad_add, Ad_smul, smul_comm c, ← smul_add]
    congr 1
    rw [smul_sub]
    abel
  show Ds2 (aC S) V (P.comb c P').K μ x + D0 (aC S) V (P.comb c P').ψ μ x + (P.p μ x + c • P'.p μ x) =
    Ds2 (aC S) V P.K μ x + D0 (aC S) V P.ψ μ x + P.p μ x + c • (Ds2 (aC S) V P'.K μ x + D0 (aC S) V P'.ψ μ x + P'.p μ x)
  rw [e1, e2, smul_add, smul_add]
  abel

/-- The second entry along the line through the Hermitian parts of the forms. -/
theorem BaseForms.second_line (P : BaseForms N S) (hV : ∀ μ x, V μ x ∈ G.carrier) (z : ℂ) (μ : Fin 4) (x : Fine) :
    (P.line z).second V μ x = matLine (P.second V μ x) z := by
  show Ds2 (aC S) V (fun μ ν y => matLine (P.K μ ν y) z) μ x + D0 (aC S) V (fun y => matLine (P.ψ y) z) μ x + matLine (P.p μ x) z = _
  rw [matLine_Ds2 hV, matLine_D0 hV, ← matLine_add, ← matLine_add]
  rfl

omit [NeZero N] in
theorem matLine_zero_left (z : ℂ) : matLine (0 : Mat) z = 0 := by simp [matLine]

/-! ### The condition on the moves -/

variable {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ} {Qj : Prop} {tb : ℝ}

/-- **The constant family through a real pair.** -/
theorem MovesInto.of_isReal (hP : P.IsReal G) (hn : BaseNums G S X n β t' V P) (ht : Qj → t' < tb)
    (hm : ∀ H : Forms, (∀ ν x, H ν x ∈ G.lieC) → FieldBounds S X n V β t H → pairMove hG (P.cfg V, P.second V) H ∈ 𝔇) :
    MovesInto hG X n β t Qj tb V 𝔇 P :=
  ⟨t', 1, fun _ => P, ht, ⟨one_pos, fun _ _ _ _ => analyticAt_const, fun _ _ _ _ _ => analyticAt_const, fun _ _ _ => analyticAt_const,
    fun _ _ _ _ => analyticAt_const, rfl, fun _ _ => hP, fun _ _ => hn⟩, fun _ _ => hm⟩

/-- **The condition does not depend on the choice of the forms of the second entry**: it holds for all forms with the same field `A'` on the bonds of `X` and
the same second entry at the interior bonds, for families with larger numbers. The family is the given one plus the line through the difference of the forms,
whose second entry vanishes. -/
theorem MovesInto.of_second (h : IsOldTerm G X 𝔇 f ϱ) (hV : ∀ μ x, V μ x ∈ G.carrier) (hm : MovesInto hG X n β t Qj tb V 𝔇 P)
    (hP' : BaseNums G S X n β t' V P') {tb' : ℝ} (ht : Qj → 4 * tb + 3 * t' ≤ tb') (hA : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, P'.A μ x = P.A μ x)
    (hs : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → P'.second V μ x = P.second V μ x) : MovesInto hG X n β t Qj tb' V 𝔇 P' := by
  obtain ⟨t₁, ε, Pf, ht₁, hB, hD⟩ := hm
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε (1 / 4) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := hε' ▸ lt_min hB.pos (by norm_num)
  have hε1 : ε' ≤ ε := hε' ▸ min_le_left _ _
  have hε2 : ε' ≤ 1 / 4 := hε' ▸ min_le_right _ _
  have hseg : segNhd ε' ⊆ segNhd ε := fun z hz => ⟨hz.1.trans_le hε1, hz.2.trans_le (by linarith only [hε1])⟩
  have hz2 : ∀ z ∈ segNhd ε', ‖z‖ ≤ 2 := fun z hz => by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    linarith only [h1, hz.1, hz.2, hε2]
  have hPn : BaseNums G S X n β t₁ V P := hB.at_I ▸ hB.nums _ (I_mem_segNhd hB.pos)
  have hm1 : ‖(-1 : ℂ)‖ ≤ 1 := by rw [norm_neg, norm_one]
  -- the difference of the forms
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = P'.comb (-1) P := ⟨_, rfl⟩
  have hδn : BaseNums G S X n β (t' + t₁) V δ := by rw [hδ]; exact hP'.comb hG hPn hm1
  have hδA : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, δ.A μ x = 0 := fun μ x hx => by
    rw [hδ]
    show P'.A μ x + (-1 : ℂ) • P.A μ x = 0
    rw [hA μ x hx, neg_one_smul, add_neg_cancel]
  have hδs : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → δ.second V μ x = 0 := fun μ x hx => by
    rw [hδ, BaseForms.second_comb, hs μ x hx, neg_one_smul, add_neg_cancel]
  have hline : ∀ {M : Mat} (z : ℂ), AnalyticAt ℂ (fun z => (1 : ℂ) • matLine M z) z := fun z => (analyticAt_matLine _ analyticAt_id).fun_const_smul
  refine ⟨t₁ + 3 * (t' + t₁), ε', fun z => { (Pf z).comb 1 (δ.line z) with base := P'.base }, fun hj => ?_, ⟨hε0, fun z hz μ x => (hB.anA z (hseg hz) μ x).add (hline z),
    fun z hz μ ν x => (hB.anK z (hseg hz) μ ν x).add (hline z), fun z hz x => (hB.anψ z (hseg hz) x).add (hline z),
    fun z hz μ x => (hB.anp z (hseg hz) μ x).add (hline z), ?_, fun r hr => ?_, fun z hz => ?_⟩, fun z hz H hH hb => ?_⟩
  · have h1 := ht₁ hj
    have h2 := ht hj
    linarith only [h1, h2]
  · -- at `z = i`
    have e : δ.line Complex.I = δ := by
      show BaseForms.mk _ _ _ _ _ = BaseForms.mk _ _ _ _ _
      congr 1
      · exact funext fun μ => funext fun x => matLine_I hG (hδn.A_mem μ x)
      · exact funext fun μ => funext fun ν => funext fun x => matLine_I hG (hδn.K_mem μ ν x)
      · exact funext fun x => matLine_I hG (hδn.ψ_mem x)
      · exact funext fun μ => funext fun x => matLine_I hG (hδn.p_mem μ x)
    have e2 : ∀ M M' : Mat, M + (1 : ℂ) • (M' + (-1 : ℂ) • M) = M' := fun M M' => by rw [one_smul, neg_one_smul]; abel
    show { (Pf Complex.I).comb 1 (δ.line Complex.I) with base := P'.base } = P'
    rw [hB.at_I, e, hδ]
    show BaseForms.mk _ _ _ _ _ = BaseForms.mk _ _ _ _ _
    congr 1
    · exact funext fun μ => funext fun x => e2 _ _
    · exact funext fun μ => funext fun ν => funext fun x => e2 _ _
    · exact funext fun x => e2 _ _
    · exact funext fun μ => funext fun x => e2 _ _
  · -- at the real numbers
    have h1 := hB.real r (hseg hr)
    have h2 : ∀ {M M' : Mat}, M ∈ G.lie → M' ∈ G.lieC → M + (1 : ℂ) • matLine M' r ∈ G.lie := fun h3 h4 => by
      rw [one_smul]; exact hG.add_mem _ h3 _ (matLine_real hG h4 r)
    exact ⟨fun μ x => h2 (h1.A μ x) (hδn.A_mem μ x), fun μ ν x => h2 (h1.K μ ν x) (hδn.K_mem μ ν x), fun x => h2 (h1.ψ x) (hδn.ψ_mem x),
      fun μ x => h2 (h1.p μ x) (hδn.p_mem μ x)⟩
  · exact { (hB.nums z (hseg hz)).comb hG (hδn.line hG hV (hz2 z hz)) (by rw [norm_one]) with }
  · have e1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ((Pf z).comb 1 (δ.line z)).cfg V μ x = (Pf z).cfg V μ x := fun μ x hx => by
      show expU ((Complex.I * aC S) • ((Pf z).A μ x + (1 : ℂ) • matLine (δ.A μ x) z)) * V μ x = expU ((Complex.I * aC S) • (Pf z).A μ x) * V μ x
      rw [hδA μ x hx, matLine_zero_left, smul_zero, add_zero]
    have e2 : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → ((Pf z).comb 1 (δ.line z)).second V μ x = (Pf z).second V μ x := fun μ x hx => by
      rw [BaseForms.second_comb, BaseForms.second_line δ hV, hδs μ x hx, matLine_zero_left, smul_zero, add_zero]
    obtain ⟨k1, k2⟩ := pairMove_agree (hG := hG) (S := S) (X := X) (q := (((Pf z).comb 1 (δ.line z)).cfg V, ((Pf z).comb 1 (δ.line z)).second V))
      (q' := ((Pf z).cfg V, (Pf z).second V)) e1 e2 H
    exact (h.congr _ _ k1 k2).2 (hD z (hseg hz) H hH hb)

/-! ### Gauge transformations -/

/-- The transforms of the forms. -/
def BaseForms.gauge (P : BaseForms N S) (u : Fine → (Mat)ˣ) : BaseForms N S := ⟨AdF1 u P.A, AdF2 u P.K, AdF0 u P.ψ, AdF1 u P.p, AdF1 u P.base⟩

variable {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- **The numbers are invariant under the gauge transformations with values in `G`**, for a gauge field which is the transform on the bonds of `X`. -/
theorem BaseNums.gauge (hG : G.LieInput) (hc : G.carrier ≤ G.complexified) (hu : ∀ x, u x ∈ G.carrier) (hnk : n ≤ S.k)
    (hV : ∀ μ y, y ∈ bondsOf (fineSet S X) μ → V' μ y = V.gauge u μ y) (h : BaseNums G S X n β t V P) : BaseNums G S X n β t V' (P.gauge u) := by
  have hA : ∀ (x : Fine) {M : Mat}, M ∈ G.lieC → Ad (u x) M ∈ G.lieC := fun x _ hM => GaugeGroup.Ad_mem_lieC hG (hc (hu x)) hM
  have hno : ∀ (x : Fine) (M : Mat), ‖Ad (u x) M‖ = ‖M‖ := fun x M => SmallPlaquettes.norm_Ad_unitary G (hu x) M
  have hhol : ∀ {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))}, Transports.IsShortest x x' γ → (V.gauge u).hol γ = u x * V.hol γ * (u x')⁻¹ :=
    fun {x x' γ} hγ => by
      have he : endpt x γ = x' := by rw [SFBounds.endpt_eq_pend]; exact hγ.2.1
      have := RegularAverages.hol_gauge V u γ x (SFBounds.chain_of_isPath γ x hγ.1)
      rw [he] at this; exact this
  have hdiff : ∀ {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))}, Transports.IsShortest x x' γ → V'.hol γ = (V.gauge u).hol γ → ∀ M M' : Mat,
      ‖Ad (V'.hol γ) (Ad (u x') M) - Ad (u x) M'‖ = ‖Ad (V.hol γ) M - M'‖ := fun {x x' γ} hγ he M M' => by
    rw [he, hhol hγ, Ad_gauge, ← Ad_sub, hno]
  refine ⟨fun μ x => hA x (h.A_mem μ x), fun μ ν x => hA x (h.K_mem μ ν x), fun x => hA x (h.ψ_mem x), fun μ x => hA x (h.p_mem μ x), fun μ ν x => ?_,
    h.nonneg, fun μ x hx => (congrArg (_ * ·) (hno x _)).trans_le (h.A_sup μ x hx), fun μ ν x hx => ?_,
    fun μ ν x hμν hx => (congrArg (_ * ·) (hno x _)).trans_le (h.K_sup μ ν x hμν hx), fun μ ν x x' γ h1 h2 h3 h4 h5 => ?_,
    fun x hx => (congrArg (_ * ·) (hno x _)).trans_le (h.ψ_sup x hx), fun x x' γ h1 h2 h3 h4 => ?_,
    fun μ x hx => (congrArg (_ * ·) (hno x _)).trans_le (h.p_sup μ x hx)⟩
  · show Ad (u x) (P.K ν μ x) = -Ad (u x) (P.K μ ν x)
    rw [h.skew μ ν x, Ad_neg]
  · have e : Transports.gradU (aC S) V' (P.gauge u).A (μ, ν) x = Ad (u x) (Transports.gradU (aC S) V P.A (μ, ν) x) := by
      have e1 := congrFun (Dfw_gauge (aC S) V u μ (P.A ν)) x
      refine Eq.trans ?_ e1
      show (aC S)⁻¹ • (Ad (V' μ x) _ - _) = (aC S)⁻¹ • (Ad (V.gauge u μ x) _ - _)
      rw [hV μ x ⟨hx.1, hx.2.1⟩]
      rfl
    rw [e, hno]; exact h.A_grad μ ν x hx
  · have e := hol_of_pairBox S (squareOffsets_nonempty μ ν) (by simp [squareOffsets]) h5 (fourD1_lt S hnk h4) h2 hV
    exact (congrArg (fun r => _ * (_ * r)) (hdiff h5 e _ _)).trans_le (h.K_holder μ ν x x' γ h1 h2 h3 h4 h5)
  · have e := hol_of_pairBox S siteOffsets_nonempty (by simp [siteOffsets]) h4 (fourD1_lt S hnk h3) h1 hV
    exact (congrArg (fun r => _ * (_ * r)) (hdiff h4 e _ _)).trans_le (h.ψ_holder x x' γ h1 h2 h3 h4)

omit [NeZero N] in
/-- The pair of the transformed forms is on `X` the transform of the pair. -/
theorem BaseForms.gauge_pair (P : BaseForms N S) (hV : ∀ μ y, y ∈ bondsOf (fineSet S X) μ → V' μ y = V.gauge u μ y) :
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (P.gauge u).cfg V' μ x = (P.cfg V).gauge u μ x) ∧
      ∀ μ x, IsInteriorBond S (fineSet S X) μ x → (P.gauge u).second V' μ x = Ad (u x) (P.second V μ x) := by
  refine ⟨fun μ x hx => ?_, fun μ x hx => ?_⟩
  · have e : (P.cfg V).gauge u = expMul (aC S) (AdF1 u P.A) (V.gauge u) := (DirectAction.expMul_gauge' (aC S) V P.A u).symm
    rw [e]
    show expU _ * V' μ x = expU _ * V.gauge u μ x
    rw [hV μ x hx]
    rfl
  · have e1 : Ds2 (aC S) V' (AdF2 u P.K) μ x = Ad (u x) (Ds2 (aC S) V P.K μ x) := by
      refine (Ds2_congr_stencil (fun ν hν => ?_) fun ν _ => ⟨rfl, rfl⟩).trans (congrFun (congrFun (Ds2_gauge (aC S) V u P.K) μ) x)
      obtain ⟨-, ⟨y1, -, y3, -⟩⟩ := hx.2 ν hν
      exact hV ν _ ⟨y1, y3⟩
    have e2 : D0 (aC S) V' (AdF0 u P.ψ) μ x = Ad (u x) (D0 (aC S) V P.ψ μ x) := by
      refine Eq.trans ?_ (congrFun (congrFun (D0_gauge (aC S) V u P.ψ) μ) x)
      show (aC S)⁻¹ • (Ad (V' μ x) _ - _) = (aC S)⁻¹ • (Ad (V.gauge u μ x) _ - _)
      rw [hV μ x hx.1]
    show Ds2 (aC S) V' (AdF2 u P.K) μ x + D0 (aC S) V' (AdF0 u P.ψ) μ x + Ad (u x) (P.p μ x) = Ad (u x) (Ds2 (aC S) V P.K μ x + D0 (aC S) V P.ψ μ x + P.p μ x)
    rw [e1, e2, Ad_add, Ad_add]

/-- **The condition at the transform of a pair**, for a term whose domain is invariant under the gauge transformations with values in `G`. -/
theorem MovesInto.gauge (h : IsOldTerm G X 𝔇 f ϱ) (hc : G.carrier ≤ G.complexified) (hu : ∀ x, u x ∈ G.carrier) (hnk : n ≤ S.k)
    (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) (h𝔇 : ∀ q ∈ 𝔇, (q.1.gauge u, AdF1 u q.2) ∈ 𝔇)
    (hV : ∀ μ y, y ∈ bondsOf (fineSet S X) μ → V' μ y = V.gauge u μ y) (hm : MovesInto hG X n β t Qj tb V 𝔇 P) :
    MovesInto hG X n β t Qj tb V' 𝔇 (P.gauge u) := by
  obtain ⟨t₁, ε, Pf, ht₁, hB, hD⟩ := hm
  have hu' : ∀ x, (u x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hu x)
  refine ⟨t₁, ε, fun z => (Pf z).gauge u, ht₁, ⟨hB.pos, fun z hz μ x => SFBounds.Ad_analyticAt analyticAt_const (hB.anA z hz μ x),
    fun z hz μ ν x => SFBounds.Ad_analyticAt analyticAt_const (hB.anK z hz μ ν x), fun z hz x => SFBounds.Ad_analyticAt analyticAt_const (hB.anψ z hz x),
    fun z hz μ x => SFBounds.Ad_analyticAt analyticAt_const (hB.anp z hz μ x), congrArg (fun P => BaseForms.gauge P u) hB.at_I, fun r hr => ?_,
    fun z hz => (hB.nums z hz).gauge hG hc hu hnk hV⟩, fun z hz H hH hb => ?_⟩
  · have h1 := hB.real r hr
    exact ⟨fun μ x => G.Ad_mem_lie (hu x) (h1.A μ x), fun μ ν x => G.Ad_mem_lie (hu x) (h1.K μ ν x), fun x => G.Ad_mem_lie (hu x) (h1.ψ x),
      fun μ x => G.Ad_mem_lie (hu x) (h1.p μ x)⟩
  · have eH : AdF1 u (AdF1 (fun x => (u x)⁻¹) H) = H := by
      funext μ x
      show Ad (u x) (Ad (u x)⁻¹ (H μ x)) = H μ x
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    have h1 : FieldBounds S X n V β t (AdF1 (fun x => (u x)⁻¹) H) := by
      refine FieldBounds.gauge hnk hN hu' (fun μ y hy => ?_) hb
      show V μ y = (u y)⁻¹ * V' μ y * ((u (y + unit _ μ))⁻¹)⁻¹
      rw [hV μ y hy]
      show V μ y = (u y)⁻¹ * (u y * V μ y * (u (y + unit _ μ))⁻¹) * ((u (y + unit _ μ))⁻¹)⁻¹
      group
    have h3 := h𝔇 _ (hD z hz _ (fun ν x => GaugeGroup.Ad_mem_lieC hG (hc (hu' x)) (hH ν x)) h1)
    obtain ⟨g1, g2⟩ := (Pf z).gauge_pair hV
    obtain ⟨k1, k2⟩ := pairMove_gauge (hG := hG) (S := S) (X := X) hu (q := ((Pf z).cfg V, (Pf z).second V))
      (q' := (((Pf z).gauge u).cfg V', ((Pf z).gauge u).second V')) g1 g2 (AdF1 (fun x => (u x)⁻¹) H)
    rw [eH] at k1 k2
    exact (h.congr _ _ k1 k2).2 h3

end CoreLean.WilsonLoop

end
