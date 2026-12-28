module

public import CoreLean.WilsonLoop.Proof.ConfinedHistoryVolume
public import CoreLean.WilsonLoop.Proof.StoppingQuantitiesAdd
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates

/-!
# The bounds of the terms at the stopping step, on `ℓ₀` and with large fields

[WL] proves `lem:term-bound` in two parts: on the term `ℓ₀` without large fields, where there are no
attached groups and no local terms, and on the terms with large fields, where the families of
attached groups and the local terms cost `e^{C_w P(X)}` per component (`eq:attached-weight`).  This
file states the two parts for the labelled terms at the stopping step and proves that together they
are the bounds `StoppingTerms.TermBound`, with the weights `ω_A(X)` whose costs are
`C_{A,n} = C_w L⁴ (M R_n)⁴`.  For the terms of a construction each part comes with quantities of its
own, and the quantities are added (`RGConstruction.StoppingQuantities.add`).

## Main definitions

* `StoppingTerms.TrivialTermBound B I`: the bounds on `ℓ₀`.
* `StoppingTerms.LargeFieldTermBound B I C_w`: the bound of the loops on the other terms, with the
  weights `e^{C_w P(X)}` of [WL] `eq:attached-weight`.
* `ZeroCouplingSetting.WLConstruction.HasTrivialTermBounds`,
  `ZeroCouplingSetting.WLConstruction.HasLargeFieldTermBounds`: the two parts for the terms of a
  construction of [WL].

## Main statements

* `StoppingTerms.TrivialTermBound.termBound`: `TermBound` from the two parts.
* `ZeroCouplingSetting.WLConstruction.HasTrivialTermBounds.hasStoppingTermBounds`: the bounds of the
  terms of a construction from the two parts.

## References

* [WL] `lem:term-bound`, `eq:term-bound`, `eq:attached-weight`, `eq:carry-product`,
  `eq:attached-condition`, `eq:nonvanishing-quantities`, `prop:nonvanishing`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace StoppingTerms

variable {W : ℂ} {L K' : ℕ} (T : StoppingTerms W L K')

/-- **[WL] `lem:term-bound` on the term `ℓ₀`**, with the constants `B = B_E(𝒞)` and `I = I_*(𝒞)`:
`|E_const,K'| ≤ B`, and on the support of `ℓ₀` the leading words are at most one in modulus and the
sum over the nonempty families is at most `e^I - 1`. -/
structure TrivialTermBound (B I : ℝ) : Prop where
  /-- `|E_const,K'| ≤ B_E(𝒞)` ([WL] `def:dressed-loop`(iv), `cor:remainder-sum`). -/
  norm_loopConstant_le : ‖T.loopConstant‖ ≤ B
  /-- `|∏ᵢ f^{(i)}_{K'}| ≤ 1`: the leading words are normalised traces of unitary matrices. -/
  norm_leadingWord_le_one : ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 →
    ‖T.leadingWord x‖ ≤ 1
  /-- `|∑_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)| ≤ e^{I_*(𝒞)} - 1`. -/
  norm_familySum_le : ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 →
    ‖T.familySum x‖ ≤ Real.exp I - 1

/-- **[WL] `lem:term-bound` on the terms with large fields** (`eq:term-bound`, with the weights
`ω_A(X) = e^{C_w P(X)}` of `eq:attached-weight`): on the support of every term `ℓ ≠ ℓ₀`,
`|Ŵ_ℓ| ≤ e^{B + I} ∏_{X ∈ Z(ℓ)} e^{C_w P(X)}`. -/
def LargeFieldTermBound (B I Cw : ℝ) : Prop :=
  ∀ ℓ, ℓ ≠ T.trivialTerm → ∀ x, (T.expansion.term ℓ).integrand x ≠ 0 →
    ‖T.dressedLoop ℓ x‖ ≤ Real.exp (B + I) * ∏ X, Real.exp (Cw * T.historyVolume ℓ X)

variable {T}

theorem TrivialTermBound.mono {B B' I I' : ℝ} (h : T.TrivialTermBound B I) (hB : B ≤ B')
    (hI : I ≤ I') : T.TrivialTermBound B' I' where
  norm_loopConstant_le := h.norm_loopConstant_le.trans hB
  norm_leadingWord_le_one := h.norm_leadingWord_le_one
  norm_familySum_le x hx := (h.norm_familySum_le x hx).trans
    (sub_le_sub_right (Real.exp_le_exp.2 hI) 1)

theorem LargeFieldTermBound.mono {B B' I I' Cw : ℝ} (h : T.LargeFieldTermBound B I Cw)
    (hB : B ≤ B') (hI : I ≤ I') : T.LargeFieldTermBound B' I' Cw :=
  fun ℓ hℓ x hx ↦ (h ℓ hℓ x hx).trans <| mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (add_le_add hB hI)) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- **The loop on `ℓ₀`** ([WL] `lem:term-bound`, "The term `ℓ₀`"): `|Ŵ_{ℓ₀}| ≤ e^{B + I}` on the
support of the term. -/
theorem TrivialTermBound.norm_dressedLoop_le {B I : ℝ} (h : T.TrivialTermBound B I)
    {x : (T.expansion.term T.trivialTerm).Field}
    (hx : (T.expansion.term T.trivialTerm).integrand x ≠ 0) :
    ‖T.dressedLoop T.trivialTerm x‖ ≤ Real.exp (B + I) := by
  rw [T.dressedLoop_trivialTerm x hx, norm_mul, Real.exp_add]
  refine mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans
    (Real.exp_le_exp.2 h.norm_loopConstant_le)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  linarith [norm_add_le (T.leadingWord x) (T.familySum x), h.norm_leadingWord_le_one x hx,
    h.norm_familySum_le x hx]

/-- **[WL] `lem:term-bound` from its two parts**, for the costs `C_{A,n} = C_w L⁴ (M R_n)⁴`,
`n ≤ K'`, with which the weights `ω_A(X)` are the weights `e^{C_w P(X)}` of `eq:attached-weight`
(`StoppingTerms.attachedWeight_eq_exp_mul_historyVolume`). -/
theorem TrivialTermBound.termBound {B I Cw : ℝ} (h : T.TrivialTermBound B I)
    (hLF : T.LargeFieldTermBound B I Cw)
    (hc : ∀ n ≤ K', T.attachedConst n =
      Cw * (T.cubeSystem.L ^ 4 * (T.cubeSystem.M * T.cubeSystem.R n) ^ 4)) :
    T.TermBound B I Cw where
  norm_loopConstant_le := h.norm_loopConstant_le
  norm_dressedLoop_le ℓ x hx := by
    by_cases hℓ : ℓ = T.trivialTerm
    · subst hℓ
      rw [prod_attachedWeight_trivialTerm, mul_one]
      exact h.norm_dressedLoop_le hx
    · refine (hLF ℓ hℓ x hx).trans_eq ?_
      congr 1
      exact Finset.prod_congr rfl fun X _ ↦ (T.attachedWeight_eq_exp_mul_historyVolume hc ℓ X).symm
  norm_familySum_le := h.norm_familySum_le
  attachedConst_le n hn := (hc n hn).le

end StoppingTerms

namespace ZeroCouplingSetting.WLConstruction

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

/-- **The bounds on the term `ℓ₀` at the stopping step of a construction** ([WL] `lem:term-bound` on
`ℓ₀`, with the quantities of `eq:nonvanishing-quantities`, and the bound of the leading words of
`prop:nonvanishing`): at every torus size and level with `m_T + q ≥ 1` there are quantities of the
stopping step (`RGConstruction.StoppingQuantities`) such that for every ensemble `𝒞` at a level
`q ≥ q_♯(c_𝒞, ḡ)` with admissible loops, every `K > j_q` and every coefficient `C ≥ 0` there are
data of the form of the loop on `ℓ₀`, with the costs `C_{A,n} = C L⁴ (M R_n)⁴`, for which the
labelled terms of the run have the bounds `StoppingTerms.TrivialTermBound` and, for loops of small
diameter with `h_y(ḡ) P_q(Cᵢ)² ≤ m_G`, the bound of the leading words
(`StoppingTerms.LeadingWordBound`).

The costs do not enter the bounds; they are part of the data, and every choice of them is allowed.

Several terms of the density can carry the label of `ℓ₀`, each with a constant `|E_i| ≤ B_E(𝒞)` of
its own. The data have one constant, so that the quantity `insertionTotal` is the source's `I_*(𝒞) +
2 B_E(𝒞)` (`TubeSetting.exists_stoppingTermsData_of_isDressed`). It has the bound which
`eq:nonvanishing-quantities` asks of `I_*(𝒞)`: `B_E(𝒞) ≤ F_E(c_𝒞) h_E(ḡ) ∑ᵢ (P/r + P)(Cᵢ)` and
`P(C)/r(C) ≤ max(2 P(C), 8) ≤ 3 P(C)` (`Loop.isolationRatio_le`, and `P(C) ≥ 3` by
`Loop.three_le`), so that it tends to zero with `ḡ` as `I_*(𝒞)` does. -/
def HasTrivialTermBounds (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∃ Q : w.rg.StoppingQuantities Λstar mT q,
    ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
      E.Admissible Λstar → w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K) (C : ℝ), 0 ≤ C →
        ∃ D : w.StoppingTermsData hg hle hK.le E,
          (∀ n, D.attachedConst n =
            C * ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.L ^ 4 *
              ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.M *
                (w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.R n) ^ 4)) ∧
          (w.stoppingTerms hg hle hmq hK.le E D).TrivialTermBound (Q.remainderSum g E.data)
            (Q.insertionTotal g E.data) ∧
          (E.SmallDiameter →
            (∀ p ∈ E.loops, Q.flatRate g * (p.1.perimeter : ℝ) ^ 2 ≤ Q.flatThreshold) →
            (w.stoppingTerms hg hle hmq hK.le E D).LeadingWordBound
              (E.loops.map fun p ↦ p.2.repConst * Q.flatRate g * (p.1.perimeter : ℝ) ^ 2).sum)

/-- **The bound of the loops on the terms with large fields at the stopping step of a construction**
([WL] `lem:term-bound`, `eq:term-bound` for `ℓ ≠ ℓ₀`, with the weights `ω_A(X) = e^{C_w P(X)}` of
`eq:attached-weight`): at every torus size and level with `m_T + q ≥ 1` there are quantities of the
stopping step such that for every ensemble `𝒞` at a level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops
and every `K > j_q` the normalised dressed loops of the run are at most
`e^{B_E(𝒞) + I_*(𝒞)} ∏_X e^{C_w P(X)}` on the support of every term `ℓ ≠ ℓ₀`
(`StoppingTerms.LargeFieldTermBound`), whatever the supplied data of the form of the loop on `ℓ₀`,
which do not enter the loops, the labels and the history volumes. -/
def HasLargeFieldTermBounds (Λstar Cw : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∃ Q : w.rg.StoppingQuantities Λstar mT q,
    ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
      E.Admissible Λstar → w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K) (D : w.StoppingTermsData hg hle hK.le E),
        (w.stoppingTerms hg hle hmq hK.le E D).LargeFieldTermBound (Q.remainderSum g E.data)
          (Q.insertionTotal g E.data) Cw

variable {w}

/-- **The bounds of the terms at the stopping step from their two parts** ([WL] `lem:term-bound`):
the bounds on `ℓ₀` and the bound on the terms with large fields give `HasStoppingTermBounds`, with
the sums of the quantities of the two parts (`RGConstruction.StoppingQuantities.add`). -/
theorem HasTrivialTermBounds.hasStoppingTermBounds {Λstar Cw : ℝ} (hCw : 0 ≤ Cw)
    (h : w.HasTrivialTermBounds Λstar) (hLF : w.HasLargeFieldTermBounds Λstar Cw) :
    w.HasStoppingTermBounds Λstar Cw := by
  intro mT q hmq
  obtain ⟨Q₁, h₁⟩ := h mT q hmq
  obtain ⟨Q₂, h₂⟩ := hLF mT q hmq
  refine ⟨Q₁.add Q₂, fun g hg hle E hE hq K hK ↦ ?_⟩
  obtain ⟨D, hc, hD, hy⟩ := h₁ g hg hle E hE hq K hK Cw hCw
  refine ⟨D, (hD.mono (Q₁.remainderSum_le_add_right Q₂ g _)
    (Q₁.insertionTotal_le_add_right Q₂ g _)).termBound
    ((h₂ g hg hle E hE hq K hK D).mono (Q₁.remainderSum_le_add_left Q₂ g _)
      (Q₁.insertionTotal_le_add_left Q₂ g _)) fun n _ ↦ hc n, fun hsmall hflat ↦ ?_⟩
  have hrate := Q₁.flatRate_le_add_right Q₂ g
  refine (hy hsmall fun p hp ↦ ?_).mono (List.sum_le_sum fun p _ ↦ ?_)
  · exact (mul_le_mul_of_nonneg_right hrate (by positivity)).trans
      ((hflat p hp).trans (min_le_left _ _))
  · have := p.2.repConst_nonneg
    gcongr

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
