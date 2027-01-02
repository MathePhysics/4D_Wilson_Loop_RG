module

public import CoreLean.WilsonLoop.Core.ThirdLinkAtTerm
public import CoreLean.WilsonLoop.Proof.CascadeSmallness
public import CoreLean.WilsonLoop.Proof.ChainRealRuns

/-!
# The bound of the third link along the runs, and `prop:chain-real` for the construction

The bound `α₁` of the third link of the chain (Core `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:third-link-identity`, (H3)) at the terms on which an operation of a run acts.  It holds with
`α₁ = C₁a_⋆`, for a factor `C₁` which is chosen before `a_⋆`.  With it `prop:chain-real` holds at
the terms of the runs of the construction, with no hypothesis on the fields but that the integrand
of the term does not vanish.

## Main statements

* `CoreLean.WilsonLoop.PreCouplingConstants.eventually_sum_opThreshold_le`: the sum of the
  thresholds `δ'_j` of the stages of an operation is small for small `γ`.
* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.exists_hasThirdLinkBounds`: the bound `α₁`
  along a run.
* `CoreLean.WilsonLoop.PreCouplingConstants.exists_eventually_exists_isWLRun_hasChainRealTerms`: the
  run data of the construction of [WL] exist with `prop:chain-real` at their terms.

## Implementation notes

**The order of the choices** is that of `Proof/ChainRunNumbers.lean`: the constants `c₀`, `A` of the
chain; the numbers of `thm:minimiser` and `thm:background-field`; `M_c`; the factor `C₀` of `ε₁` and
`α₀`; the factor `C₁` of `α₁`; `M` and `a_⋆`; and `γ`, for which the errors of the boxes and the sum
of the `δ'_j` are at most `a_⋆`.

## References

* Core, `prop:chain-real`, `lem:third-link-identity`, `prop:chain-regular`, `eq:chain-constants`,
  `eq:a-star`, `sec:constants`, `lem:cascade-factor`.
* [WL] `def:construction`, `lem:depth`, `app:constants`.
-/

@[expose] public section

open Filter Finset Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace PreCouplingConstants

open ParameterConstants.TubeSetting

/-- **The sum of the thresholds `δ'_j` of the stages is small for small `γ`** (Core, the proof of
`prop:chain-regular`; [WL] `lem:depth`): `Σ_{n - N_n ≤ j ≤ n} δ'_j ≤ b` for every `b > 0`, at all
orders `n ≤ k` of all tube settings of constants chosen before `γ`.  The thresholds increase with
the order, and `N_n` is at most `log ĝ_n⁻²`. -/
theorem eventually_sum_opThreshold_le {L : ℕ} (C : PreCouplingConstants L) {b : ℝ} (hb : 0 < b) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ n ≤ S.k,
      ∑ j ∈ Icc (n - S.cubeSystem.depth PC.admissibleConstants S.ref n) n,
        PC.admissibleConstants.opThreshold S.ref j ≤ b := by
  filter_upwards [C.eventually_mul_depth_le_rpow 1 one_pos,
    (eventually_couplingThreshold_ref (2 * C.A₁) (C.p₁ + 1)
      (eventually_le_nhds hb)).atConstants C,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (Real.exp_pos (-C.p₁)))]
    with γ hN hsum hγp hγ S n hn
  set l := Real.log (S.ref n ^ (-2 : ℤ)) with hl
  have hl2 : 2 ≤ l := S.two_le_log_ref n
  have hA₁ : 0 < C.A₁ := (C.toParameterConstants γ hγ).A₁_pos
  have hN' := hN hγ S n hn
  rw [one_mul, Real.rpow_one] at hN'
  have hδ : 0 ≤ couplingThreshold C.A₁ C.p₁ (S.ref n) :=
    (S.couplingThreshold_ref_pos hA₁ _ n).le
  refine (Finset.sum_le_card_nsmul _ _ _ fun j hj ↦
    couplingThreshold_le_couplingThreshold hA₁.le (S.ref_pos j) (ref_le_ref (mem_Icc.1 hj).2)
      (S.ref_lt_one n) ((S.tube.ref_le_gamma _).trans hγp)).trans ?_
  rw [nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (c := 2 * l) ?_ hδ)
    ((hsum hγ S n).trans' (le_of_eq ?_))
  · rw [Nat.card_Icc]
    refine (Nat.cast_le (α := ℝ).2 (show _ ≤ S.cubeSystem.depth
      (C.toParameterConstants γ hγ).admissibleConstants S.ref n + 1 by omega)).trans ?_
    push_cast
    linarith
  · change 2 * l * (C.A₁ * S.ref n * l ^ C.p₁) = 2 * C.A₁ * S.ref n * l ^ (C.p₁ + 1)
    rw [Real.rpow_add_one (by positivity)]
    ring

end PreCouplingConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

/-- **The bound `α₁` of the third link along the runs** (Core, `lem:third-link-identity`, (H3),
`eq:chain-constants`): there are `c₀ > 0` and `A' ≥ 1`, depending on `G`, `r_G` and `L`, with the
following property.  Let run data have the numbers of the chain with a factor `C₁`
(`HasChainNumbers`), where `C₁ ≥ A'(1 + B₆)((B₃ + 1)C₀ + 1)` for the factor `C₀ ≥ 2` of `ε₁` and
`α₀` in `prop:chain-regular`.  Let `Cϑ ε_n + Σ_{h ≤ j ≤ n} δ'_j ≤ a_⋆` at every order.  Then the
bound holds at the terms of the run with `α₁ = C₁a_⋆`. -/
theorem exists_hasThirdLinkBounds {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ A' : ℝ, 0 < c₀ ∧ 1 ≤ A' ∧ ∀ {PC : ParameterConstants L} {S : PC.TubeSetting}
      {𝔇 : RunData S.cubeSystem G} {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers}
      {A c a B₃ Cϑ Cp Cα C₀ C₁ : ℝ}, 𝔇.c.r = r → 1 ≤ A →
      L * 𝔇.c.minimiser.R₂ * 𝔇.c.minimiser.M₁ ≤ L ^ 𝔇.c.eMc →
      S.HasChainNumbers 𝔇 Kd Kc c₀ A c a C₁ → 2 ≤ C₀ →
      A' * ((1 + Kd.B₆) * ((𝔇.c.minimiser.B₃ + 1) * C₀ + 1)) ≤ C₁ → 0 ≤ Cϑ →
      (∀ n ≤ S.k, Cϑ * couplingThreshold PC.A₀ PC.p₀ (S.ref n) +
        ∑ j ∈ Icc ((𝔇.op n).oldOrder n) n, (𝔇.op n).δ' j ≤ (𝔇.op n).aStar) →
      S.HasThirdLinkBounds 𝔇 Kd B₃ Cϑ Cp Cα C₀ fun n ↦ C₁ * (𝔇.op n).aStar := by
  obtain ⟨c₀, A', hc₀, hA', H⟩ :=
    Label.RChoice.exists_hasThirdLinkBound hr G.lieInput_of_compactSpace L
  refine ⟨c₀, A', hc₀, hA', ?_⟩
  rintro PC S 𝔇 Kd Kc A c a B₃ Cϑ Cp Cα C₀ C₁ rfl hA hMc hN hC₀ hC₁ hCϑ hsum β x hx n hn _ ⟨i, rfl⟩
    ρ hρ R T y hy z v W₀ h
  set P := 𝔇.op (n + 1)
  set K := 𝔇.c.minimiser
  obtain ⟨PN, hPN⟩ := hN.exists_isChainCentreNumbers
  have ha := P.aStar_pos
  have hB₃ := K.one_le_B₃
  have hB₆ := Kd.B₆_nonneg
  have hCd := Kd.one_le_Cd
  have hCd' : 1 ≤ Kd.Cd' := Kd.one_le_Cd'
  have hB₂ := hPN.isPos.B₂_nonneg
  have hCpf := hPN.isPos.Cpf_nonneg
  have hδ (j : ℕ) : 0 ≤ P.δ' j := (P.δ'_pos j).le
  have hε₀ : 0 ≤ Cϑ * (S.parameterSystem x).ε (n + 1) :=
    mul_nonneg hCϑ (S.couplingThreshold_ref_pos PC.A₀_pos _ (n + 1)).le
  have hsum' : Cϑ * (S.parameterSystem x).ε (n + 1) +
    ∑ j ∈ Icc (P.oldOrder (n + 1)) (n + 1), P.δ' j ≤ P.aStar := hsum (n + 1) hn
  obtain ⟨q, hq⟩ : ∃ q, q = (K.B₃ + 1) * C₀ + 1 := ⟨_, rfl⟩
  have hq₀ : C₀ ≤ q := by rw [hq]; nlinarith
  have hqC : q ≤ C₁ := by
    refine le_trans ?_ (hq ▸ hC₁)
    have : q ≤ (1 + Kd.B₆) * q := le_mul_of_one_le_left (by linarith) (by linarith)
    exact this.trans (le_mul_of_one_le_left (by linarith) hA')
  have hC₁' : 0 ≤ C₁ := by linarith
  -- `C'_d C₁ a_⋆ ≤ a^v_1`, by the numbers of the chain
  have hCa : Kd.Cd' * (C₁ * P.aStar) ≤ K.a₁v := by
    obtain ⟨ε, hε, hε'⟩ := (hN.isChainDataNumbers (n + 1) hn (ε₁ := 0) (α₀ := C₁ * P.aStar)
      (α₁ := 0) (by positivity) le_rfl (by positivity)).exists_ε
    refine (mul_le_mul_of_nonneg_left (le_trans ?_ hε) (by linarith)).trans hε'
    have hc := hPN.c_pos
    refine le_trans ?_ (le_mul_of_one_le_left ?_ hA)
    · have h₁ : 0 ≤ Kc.B₂ * (Kc.Cpf * (C₁ * P.aStar) + 0) := by positivity
      have h₂ : 0 ≤ (K.B₃ + 4) * c := by positivity
      linarith
    · positivity
  have hle : C₁ * P.aStar ≤ K.a₁v := (le_mul_of_one_le_left (by positivity) hCd').trans hCa
  have hbound {t : ℝ} (ht : t ≤ P.aStar) : A' * ((1 + Kd.B₆) *
      (K.B₃ * (C₀ * P.aStar) + C₀ * P.aStar + t)) ≤ C₁ * P.aStar := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC₁ ha.le)
    rw [mul_assoc A', mul_assoc (1 + Kd.B₆)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by linarith)
    linarith
  intro j hj b hb hbW
  refine (H (hN.isStageNumbers x hx (n + 1) hn).toIsStageSetting hPN.isStageFieldConstant
    hPN.hasSupportMovedMinimiser hMc hPN.B₃_mul_a₁v_le hε₀
    (mul_le_mul_of_nonneg_right hC₀ ha.le) (by positivity) ?_ (fun j hj hjn ↦ ?_) h (fun X hX ↦ ?_)
    j hj b hb hbW).trans ?_
  · exact ((mul_le_mul_of_nonneg_right (hq₀.trans hqC) ha.le).trans hle).trans
      ((le_mul_of_one_le_left K.a₁v_pos.le hB₃).trans hPN.B₃_mul_a₁v_le)
  · refine (mul_le_mul_of_nonneg_left (le_trans ?_ (hbound
      (t := Cϑ * (S.parameterSystem x).ε (n + 1) + P.δ' j) ?_)) (by linarith)).trans hCa
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by linarith)
      have : 0 ≤ C₀ * P.aStar := by positivity
      rw [add_assoc]
      exact add_le_add_left (le_add_of_nonneg_right this) _
    · exact (add_le_add_right (Finset.single_le_sum (fun j _ ↦ hδ j) (mem_Icc.2 ⟨hj, hjn⟩)) _).trans
        hsum'
  · rw [CoreTerm.integrand_rDecompositionTerm] at hy
    exact CoreTerm.operationGaugeProduct_ne_zero_of_operationGaugeFactor_ne_zero (hρ X hX)
      (CoreTerm.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero _ P 𝔇.hL _ hX
        (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul hy)))
  · rw [add_assoc (K.B₃ * (C₀ * P.aStar) + C₀ * P.aStar)]
    exact hbound hsum'

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

/-- **Run data of the construction exist with `prop:chain-real` at their terms** ([WL]
`def:construction`; Core, `prop:chain-real`, `prop:chain-regular`, `lem:third-link-identity`,
`sec:constants`): there are `c₀ > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L`, with the
following property.  Let `P` be a setting whose numbers of `thm:minimiser` are numbers of the chain
for constants `c₀' ≤ c₀` and `A₁ ≥ A`, with `C'_d ≥ 15N`
(`ZeroCouplingSetting.exists_eventually_chainRunConstants`); other results on the same runs can ask
for other constants.
Then, for small `a_⋆` and small `γ`, there are run data of the construction as in
`eventually_exists_isWLRun_hasChainRegularTerms`, at whose terms `prop:chain-real` holds
(`TubeSetting.HasChainRealTerms`), for `ε₁ = α₀ = C₀a_⋆` and the bound `α₁ = C₁a_⋆` of the third
link (`TubeSetting.HasThirdLinkBounds`).  The factors `C₀ ≥ 2B₃` and `C₁` are chosen before `a_⋆`,
and `a_⋆` before `γ`.  There is no hypothesis on the fields but that
the integrand of the term `τ_{t,𝒳}` does not vanish.

The property is stated on the tori which admit the step `k` (`TubeSetting.Admits`), since the run
data satisfy the hypotheses of the operation there only (`RunFamily.IsWLRun`). -/
theorem exists_eventually_exists_isWLRun_hasChainRealTerms [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)] {r : ℝ}
    (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 1 ≤ A ∧ ∀ {c₀' A₁ : ℝ}, c₀' ≤ c₀ → A ≤ A₁ →
      ∀ (P : ZeroCouplingSetting G L), P.r = r →
      ∀ {PN : PropagatorNumbers L P.K.R₂} {Kd : BackgroundFieldNumbers}
        {Kc : CriticalExpansionNumbers} {c a : ℝ},
      P.K.IsChainCentreNumbers P.isLogRadius G.lieInput_of_compactSpace PN Kd Kc c₀' A₁ c a →
      15 * N ≤ Kd.Cd' →
      ∀ {eMc : ℕ}, P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc →
      P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc →
      (∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
        P.K.HasOperationTestsThresholds P.isLogRadius G.lieInput_of_compactSpace eMc b.c₉) →
      P.K.HasStageRoomThresholds P.isLogRadius G.lieInput_of_compactSpace eMc →
      ∀ {Cu a₂ : ℝ}, 0 < a₂ →
      P.K.IsCutConstant P.isLogRadius G.lieInput_of_compactSpace Cu a₂ eMc →
      ∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
      ∃ C₂₄ : ℝ, 1 ≤ C₂₄ ∧ ∃ C₀ > 0, 2 * P.K.B₃ ≤ C₀ ∧ ∃ C₁ ≥ C₀, ∃ aCirc > 0, ∃ Mmin : ℕ,
        ∀ Q, P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q →
        P.K.IsHistoryThreshold P.isLogRadius G.lieInput_of_compactSpace eMc aCirc ∧
          ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q → 0 < C.p₀ →
            C.κs ≤ wlCascadeBeta / 4 → ∀ aStar : ℝ,
            Mmin ≤ L ^ C.m → 0 < aStar → aStar ≤ aCirc →
              ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
                (R : (C.toParameterConstants γ hγ).TubeSetting → RunNumbers),
                ∃ 𝔇 : (C.toParameterConstants γ hγ).RunFamily G, 𝔇.IsWLRun P ∧ 𝔇.HasTermBounds T ∧
                  ∀ S, (𝔇.runData S).HasPreCouplingNumbers P.K eMc Q.O ∧
                    (𝔇.runData S).HasRunNumbers (R S) ∧
                    (𝔇.runData S).c.HasOperationNumbers
                      (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ∧
                    (𝔇.runData S).s = b.smallness ((L ^ C.m : ℕ) : ℝ) ∧
                    S.HasChainNumbers (𝔇.runData S) Kd Kc c₀' A₁ c a C₁ ∧
                    S.HasThirdLinkBounds (𝔇.runData S) Kd P.K.B₃
                      (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
                      (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀
                      (fun n ↦ C₁ * ((𝔇.runData S).op n).aStar) ∧
                    (S.Admits → S.HasChainRealTerms (𝔇.runData S) Kd Kc P.K.B₃
                      (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7) (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6)
                      (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) C₀
                      fun n ↦ C₁ * ((𝔇.runData S).op n).aStar) := by
  obtain ⟨c₁, A, hc₁, hA, Hreal⟩ :=
    ParameterConstants.TubeSetting.exists_hasChainRealTerms (G := G) hr L
  obtain ⟨c₂, A', hc₂, hA', Hthird⟩ :=
    ParameterConstants.TubeSetting.exists_hasThirdLinkBounds (G := G) hr L
  refine ⟨min c₁ c₂, A, lt_min hc₁ hc₂, hA, ?_⟩
  intro c₀' A₁ hc₀' hA₁ P hP PN Kd Kc c a hN _hCd eMc hH hbox htest hroom Cu a₂ ha₂ hCu b
  obtain ⟨C₂₄, hC₂₄, C₀, hC₀, hB₃, H⟩ :=
    eventually_exists_isWLRun_hasChainRegularTerms P hN hH hbox htest hroom ha₂ hCu b
  obtain ⟨C₁, hC₁, hC₁'⟩ : ∃ C₁ ≥ C₀, A' * ((1 + Kd.B₆) * ((P.K.B₃ + 1) * C₀ + 1)) ≤ C₁ :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨aCirc, haC, Mmin, H⟩ := H C₁
  refine ⟨C₂₄, hC₂₄, C₀, hC₀, hB₃, C₁, hC₁, aCirc, haC, Mmin, fun Q hQ ↦
    ⟨(H Q hQ).1, fun C hC hp hκ aStar hM ha ha' ↦ ?_⟩⟩
  have hϑ : ∀ᶠ e in 𝓝 (0 : ℝ), 5 * C₂₄ * ((L ^ C.m : ℕ) : ℝ) ^ 7 * e ≤ aStar / 2 :=
    (tendsto_id.const_mul _).eventually_le_const (by simpa using ha)
  filter_upwards [(H Q hQ).2 C hC hp hκ aStar hM ha ha',
    C.eventually_sum_opThreshold_le (half_pos ha),
    (ParameterConstants.TubeSetting.eventually_couplingThreshold_ref C.A₀ C.p₀ hϑ).atConstants C]
    with γ h hsum hϑ hγ T R
  obtain ⟨𝔇, hWL, hT, hS⟩ := h hγ T R
  refine ⟨𝔇, hWL, hT, fun S ↦ ?_⟩
  obtain ⟨hnum, hrun, hop, hs, hch, hreg⟩ := hS S
  have hR := 𝔇.isRunData S
  have hB₃' : (𝔇.runData S).c.minimiser.B₃ = P.K.B₃ :=
    hnum.transport (p := fun _ _ K _ _ ↦ K.B₃ = P.K.B₃) (hr := P.isLogRadius) rfl
  have hMc : L * (𝔇.runData S).c.minimiser.R₂ * (𝔇.runData S).c.minimiser.M₁ ≤
      L ^ (𝔇.runData S).c.eMc := by
    refine hnum.transport (p := fun _ _ K eMc _ ↦ L * K.R₂ * K.M₁ ≤ L ^ eMc)
      (hr := P.isLogRadius) ?_
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans
      hQ.L_mul_R₂_add_one_mul_M₁_le
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hr' : (𝔇.runData S).c.r = r := hnum.r_eq.trans hP
  have ha₀ (n : ℕ) := ((𝔇.runData S).op n).aStar_pos.le
  have hle (n : ℕ) : C₀ * ((𝔇.runData S).op n).aStar ≤ C₁ * ((𝔇.runData S).op n).aStar :=
    mul_le_mul_of_nonneg_right hC₁ (ha₀ n)
  have hthird := Hthird (B₃ := P.K.B₃) (Cϑ := 5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7)
    (Cp := 5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6) (Cα := b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7) hr'
    (hA.trans hA₁) hMc (hch.mono (hc₀'.trans (min_le_right _ _)) (hA₀.trans hA₁) le_rfl)
    (by linarith [P.K.one_le_B₃]) (hB₃' ▸ hC₁') (by positivity) fun n hn ↦ ?_
  · exact ⟨hnum, hrun, hop, hs, hch, hthird, fun hAd ↦ Hreal hr' (hB₃' ▸ hB₃)
      (hch.mono (hc₀'.trans (min_le_left _ _)) hA₀ hA₁) (hreg hAd)
      (fun n _ ↦ mul_nonneg (hC₀.le.trans hC₁) (ha₀ n))
      (fun n hn ↦ (hch.isChainDataNumbers n hn (hle n) (hle n) le_rfl).mono hA₀ hA₁) hthird⟩
  have h₁ := hϑ hγ S n
  have h₂ := hsum hγ S n hn
  rw [(hop n).2, OperationParams.oldOrder, hR.depth_eq, hR.δ'_eq]
  exact (add_le_add h₁ h₂).trans_eq (add_halves aStar)

end PreCouplingConstants

end CoreLean.WilsonLoop
